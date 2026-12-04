/-
  LeanMultisig.Program.ProposalIx
  On-chain sBPF handlers for:
  - `proposal_create`
  - `proposal_activate`
  - `proposal_approve`
  - `proposal_reject`
  - `proposal_cancel` / `proposal_cancel_v2`
-/
import LeanSVM
import Geppetto
import LeanMultisig.Wire.Discriminators
import LeanMultisig.Wire.Errors
import LeanMultisig.Wire.Seeds
import LeanMultisig.Wire.Borsh
import LeanMultisig.Geppetto.Accounts
import LeanMultisig.Geppetto.Helpers

namespace LeanMultisig.Geppetto.ProposalIx

open LeanSVM
open LeanMultisig.Wire
open LeanMultisig.Geppetto.Accounts
open LeanMultisig.Geppetto.Helpers

@[noinline] private def findProposalBumpLoop
    (expectedKeyPtr multisigKeyPtr progIdPtr buf : Ptr) (b : UInt8) : SolanaM UInt8 := do
  rawStoreU8 (buf + 35) b
  let outPtr := buf + 64
  let slices := buf + 96
  let rc ← sha256 slices 8 outPtr
  SolanaM.require (rc == 0) Errors.invalidAccount
  let eq ← pubkeyEq expectedKeyPtr outPtr
  if eq then return b
  if h : b == 0 then SolanaM.fail Err.invalidSeeds
  else findProposalBumpLoop expectedKeyPtr multisigKeyPtr progIdPtr buf (b - 1)
termination_by b.toNat
decreasing_by
  have hne : b ≠ 0 := by intro h0; simp [h0] at h
  have h1 : (1 : UInt8).toNat = 1 := rfl
  have hpos : 0 < b.toNat := by
    have hnz : b.toNat ≠ 0 := fun hz => hne (UInt8.toNat_inj.mp (by rw [hz]; rfl))
    omega
  change (b - 1).toNat < b.toNat
  rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]
  omega

@[noinline] private def findProposalBump
    (expectedKeyPtr multisigKeyPtr : Ptr) (txIdx : UInt64) (progIdPtr : Ptr) : SolanaM UInt8 := do
  let buf ← stackAlloc 224
  rawStoreU64 buf Seeds.tagMultisig
  rawStoreU64 (buf + 8)  Seeds.tagTx0
  rawStoreU16 (buf + 16) Seeds.tagTx1
  rawStoreU8  (buf + 18) Seeds.tagTx2
  rawStoreU64 (buf + 19) Seeds.tagProposal
  rawStoreU64 (buf + 27) txIdx
  Geppetto.Pda.writePdaMarker (buf + 36)
  let slices := buf + 96
  Geppetto.Pda.writeShaSlice slices 0 buf 8
  Geppetto.Pda.writeShaSlice slices 1 multisigKeyPtr 32
  Geppetto.Pda.writeShaSlice slices 2 (buf + 8) 11
  Geppetto.Pda.writeShaSlice slices 3 (buf + 27) 8
  Geppetto.Pda.writeShaSlice slices 4 (buf + 19) 8
  Geppetto.Pda.writeShaSlice slices 5 (buf + 35) 1
  Geppetto.Pda.writeShaSlice slices 6 progIdPtr 32
  Geppetto.Pda.writeShaSlice slices 7 (buf + 36) 21
  findProposalBumpLoop expectedKeyPtr multisigKeyPtr progIdPtr buf 255

@[noinline] private def initProposalPda
    (sysProg rentPayer proposal multisig : AccountView)
    (progId : Ptr) (txIdx space : UInt64) (propBump : UInt8) : SolanaM Unit := do
  let sbuf ← stackAlloc 112
  let tagBuf ← stackAlloc 40
  rawStoreU64 tagBuf Seeds.tagMultisig
  rawStoreU64 (tagBuf + 8) Seeds.tagTx0
  rawStoreU16 (tagBuf + 16) Seeds.tagTx1
  rawStoreU8  (tagBuf + 18) Seeds.tagTx2
  rawStoreU64 (tagBuf + 19) Seeds.tagProposal
  rawStoreU64 (tagBuf + 27) txIdx
  rawStoreU8  (tagBuf + 35) propBump
  let signersArr ← writePdaSigner6 sbuf tagBuf 8 (AccountView.keyPtr multisig) 32 (tagBuf + 8) 11 (tagBuf + 27) 8 (tagBuf + 19) 8 (tagBuf + 35) 1
  allocateAndAssignPda sysProg rentPayer proposal progId space signersArr

/-- `proposal_create`
    Accounts:
      0. `multisig`
      1. `proposal` (writable PDA)
      2. `creator` (signer)
      3. `rent_payer` (signer, writable)
      4. `system_program`
    Args (after 8B disc): `transaction_index: u64`, `draft: u8`
-/
@[noinline] def proposalCreate (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  let multisig := a0
  let proposal ← AccountView.nextCursor multisig
  let creator ← AccountView.nextCursor proposal
  let rentPayerRaw ← AccountView.nextCursor creator
  let sysProg ← AccountView.nextCursor rentPayerRaw
  let rentPayer ← AccountView.resolveDup rentPayerRaw 2 creator
  AccountView.requireNonDup multisig
  AccountView.requireNonDup proposal
  let _proposalW  ← Geppetto.Safe.checkWritable proposal
  let _creatorS   ← Geppetto.Safe.checkSigner creator
  let _rentPayerM ← Geppetto.Safe.checkMutSigner rentPayer
  let _sysProgV   ← Geppetto.Safe.checkSystemProg sysProg

  let msBumpOff ← MultisigAcc.validateAndBumpOff multisig progId
  let msPtr := AccountView.dataPtr multisig
  let (txIdx, off1) ← Borsh.readU64 ixPtr ixLen 8
  let (draftByte, _) ← Borsh.readU8 ixPtr ixLen off1

  let maxTxIdx ← rawLoadU64 (msPtr + MultisigAcc.offTxIndex)
  let staleIdx ← rawLoadU64 (msPtr + MultisigAcc.offStaleTxIndex)
  SolanaM.require (txIdx > 0 && txIdx ≤ maxTxIdx) Errors.invalidTransactionIndex
  SolanaM.require (txIdx > staleIdx) Errors.staleProposal

  -- Creator must be member with Initiate (1) or Vote (2)
  let (isMem, _, mask) ← MultisigAcc.findMember multisig msBumpOff (AccountView.keyPtr creator)
  SolanaM.require isMem Errors.notAMember
  SolanaM.require ((mask &&& 3) != 0) Errors.unauthorized

  let propBump ← findProposalBump (AccountView.keyPtr proposal) (AccountView.keyPtr multisig) txIdx progId
  let membersLen ← rawLoadU32 (msPtr + MultisigAcc.membersLenOff msBumpOff)
  let space : UInt64 := 8 + 32 + 8 + 1 + 8 + 1 + 3 * (4 + membersLen.toUInt64 * 32)

  let curLen ← AccountView.dataLen proposal
  if curLen == 0 then
    initProposalPda sysProg rentPayer proposal multisig progId txIdx space propBump
  else
    SolanaM.require (curLen ≥ space) Err.accountDataTooSmall

  let now ← getClockTimestamp
  let pPtr := AccountView.dataPtr proposal
  rawStoreU64 (pPtr + ProposalAcc.offDisc) Discriminators.accProposal
  pubkeyCopy (pPtr + ProposalAcc.offMultisig) (AccountView.keyPtr multisig)
  rawStoreU64 (pPtr + ProposalAcc.offTxIndex) txIdx
  let statusByte : UInt8 := if draftByte != 0 then ProposalAcc.statusDraft else ProposalAcc.statusActive
  rawStoreU8  (pPtr + ProposalAcc.offStatus) statusByte
  rawStoreU64 (pPtr + ProposalAcc.offTs) now
  rawStoreU8  (pPtr + 57) propBump
  rawStoreU32 (pPtr + 58) 0 -- approved.len = 0
  rawStoreU32 (pPtr + 62) 0 -- rejected.len = 0
  rawStoreU32 (pPtr + 66) 0 -- cancelled.len = 0

/-- `proposal_activate`
    Accounts: 0. `multisig`, 1. `member` (signer), 2. `proposal` (writable)
-/
@[noinline] def proposalActivate (a0 : AccountView) (progId : Ptr) : SolanaM Unit := do
  let multisig := a0
  let member ← AccountView.nextCursor multisig
  let proposal ← AccountView.nextCursor member
  AccountView.requireNonDup multisig
  AccountView.requireSigner member
  AccountView.requireNonDup proposal
  AccountView.requireWritable proposal

  let msBumpOff ← MultisigAcc.validateAndBumpOff multisig progId
  let msPtr := AccountView.dataPtr multisig
  let _propBumpOff ← ProposalAcc.validateAndBumpOff proposal (AccountView.keyPtr multisig) progId
  let pPtr := AccountView.dataPtr proposal

  let (isMem, _, mask) ← MultisigAcc.findMember multisig msBumpOff (AccountView.keyPtr member)
  SolanaM.require isMem Errors.notAMember
  SolanaM.require ((mask &&& 1) != 0) Errors.unauthorized

  let st ← rawLoadU8 (pPtr + ProposalAcc.offStatus)
  SolanaM.require (st == ProposalAcc.statusDraft) Errors.invalidProposalStatus
  let txIdx ← rawLoadU64 (pPtr + ProposalAcc.offTxIndex)
  let staleIdx ← rawLoadU64 (msPtr + MultisigAcc.offStaleTxIndex)
  SolanaM.require (txIdx > staleIdx) Errors.staleProposal

  let now ← getClockTimestamp
  rawStoreU8  (pPtr + ProposalAcc.offStatus) ProposalAcc.statusActive
  rawStoreU64 (pPtr + ProposalAcc.offTs) now

/-- Insert a 32-byte key at `insertPos` inside a Borsh `Vec<Pubkey>` at `vecOff`,
    shifting `[insertPos .. totalEnd)` right by 32 bytes. -/
@[noinline] private def insertKeyAt
    (dPtr vecOff totalEnd : Ptr) (insIdx vecLen : UInt32) (keyPtr : Ptr) (dLen : UInt64) : SolanaM Unit := do
  SolanaM.require (totalEnd + 32 ≤ dLen) Err.accountDataTooSmall
  let insertOff := vecOff + 4 + insIdx.toUInt64 * 32
  SolanaM.require (totalEnd ≥ insertOff) Err.invalidAccountData
  let tailBytes := totalEnd - insertOff
  if tailBytes > 0 then
    copyBwd (dPtr + insertOff + 32) (dPtr + insertOff) tailBytes
  pubkeyCopy (dPtr + insertOff) keyPtr
  rawStoreU32 (dPtr + vecOff) (vecLen + 1)

/-- Remove a 32-byte key at `remIdx` inside a Borsh `Vec<Pubkey>` at `vecOff`,
    shifting `[remPos + 32 .. totalEnd)` left by 32 bytes. -/
@[noinline] private def removeKeyAt
    (dPtr vecOff totalEnd : Ptr) (remIdx vecLen : UInt32) : SolanaM Unit := do
  let remOff := vecOff + 4 + remIdx.toUInt64 * 32
  SolanaM.require (totalEnd ≥ remOff + 32) Err.invalidAccountData
  let tailBytes := totalEnd - (remOff + 32)
  if tailBytes > 0 then
    copyFwd (dPtr + remOff) (dPtr + remOff + 32) tailBytes 0
  rawStoreU32 (dPtr + vecOff) (vecLen - 1)

/-- `proposal_approve`
    Accounts: 0. `multisig`, 1. `member` (signer), 2. `proposal` (writable)
-/
@[noinline] def proposalApprove (a0 : AccountView) (progId : Ptr) : SolanaM Unit := do
  let multisig := a0
  let member ← AccountView.nextCursor multisig
  let proposal ← AccountView.nextCursor member
  AccountView.requireNonDup multisig
  AccountView.requireSigner member
  AccountView.requireNonDup proposal
  AccountView.requireWritable proposal

  let msBumpOff ← MultisigAcc.validateAndBumpOff multisig progId
  let msPtr := AccountView.dataPtr multisig
  let propBumpOff ← ProposalAcc.validateAndBumpOff proposal (AccountView.keyPtr multisig) progId
  let pPtr := AccountView.dataPtr proposal
  let pLen ← AccountView.dataLen proposal

  let (isMem, _, mask) ← MultisigAcc.findMember multisig msBumpOff (AccountView.keyPtr member)
  SolanaM.require isMem Errors.notAMember
  SolanaM.require ((mask &&& 2) != 0) Errors.unauthorized

  let st ← rawLoadU8 (pPtr + ProposalAcc.offStatus)
  SolanaM.require (st == ProposalAcc.statusActive) Errors.invalidProposalStatus
  let txIdx ← rawLoadU64 (pPtr + ProposalAcc.offTxIndex)
  let staleIdx ← rawLoadU64 (msPtr + MultisigAcc.offStaleTxIndex)
  SolanaM.require (txIdx > staleIdx) Errors.staleProposal

  let appOff := propBumpOff + 1
  let resA ← ProposalAcc.findKeyInVec pPtr appOff (AccountView.keyPtr member)
  let foundA := ProposalAcc.vecFound resA
  let insIdxA := ProposalAcc.vecIdx resA
  let lenA := ProposalAcc.vecLen resA
  SolanaM.require (!foundA) Errors.alreadyApproved

  let rejOff := appOff + 4 + lenA.toUInt64 * 32
  let resR ← ProposalAcc.findKeyInVec pPtr rejOff (AccountView.keyPtr member)
  let foundR := ProposalAcc.vecFound resR
  let remIdxR := ProposalAcc.vecIdx resR
  let lenR := ProposalAcc.vecLen resR
  let canOff := rejOff + 4 + lenR.toUInt64 * 32
  let lenC ← rawLoadU32 (pPtr + canOff)
  let totalEnd := canOff + 4 + lenC.toUInt64 * 32

  -- Remove from rejected if present
  let totalEnd' ←
    if foundR then
      removeKeyAt pPtr rejOff totalEnd remIdxR lenR
      pure (totalEnd - 32)
    else
      pure totalEnd

  -- Insert into approved
  insertKeyAt pPtr appOff totalEnd' insIdxA lenA (AccountView.keyPtr member) pLen
  let newLenA := lenA + 1
  let threshold ← rawLoadU16 (msPtr + MultisigAcc.offThreshold)
  if newLenA ≥ threshold.toUInt32 then
    let now ← getClockTimestamp
    rawStoreU8  (pPtr + ProposalAcc.offStatus) ProposalAcc.statusApproved
    rawStoreU64 (pPtr + ProposalAcc.offTs) now

/-- `proposal_reject`
    Accounts: 0. `multisig`, 1. `member` (signer), 2. `proposal` (writable)
-/
@[noinline] def proposalReject (a0 : AccountView) (progId : Ptr) : SolanaM Unit := do
  let multisig := a0
  let member ← AccountView.nextCursor multisig
  let proposal ← AccountView.nextCursor member
  AccountView.requireNonDup multisig
  AccountView.requireSigner member
  AccountView.requireNonDup proposal
  AccountView.requireWritable proposal

  let msBumpOff ← MultisigAcc.validateAndBumpOff multisig progId
  let msPtr := AccountView.dataPtr multisig
  let propBumpOff ← ProposalAcc.validateAndBumpOff proposal (AccountView.keyPtr multisig) progId
  let pPtr := AccountView.dataPtr proposal
  let pLen ← AccountView.dataLen proposal

  let (isMem, _, mask) ← MultisigAcc.findMember multisig msBumpOff (AccountView.keyPtr member)
  SolanaM.require isMem Errors.notAMember
  SolanaM.require ((mask &&& 2) != 0) Errors.unauthorized

  let st ← rawLoadU8 (pPtr + ProposalAcc.offStatus)
  SolanaM.require (st == ProposalAcc.statusActive) Errors.invalidProposalStatus
  let txIdx ← rawLoadU64 (pPtr + ProposalAcc.offTxIndex)
  let staleIdx ← rawLoadU64 (msPtr + MultisigAcc.offStaleTxIndex)
  SolanaM.require (txIdx > staleIdx) Errors.staleProposal

  let appOff := propBumpOff + 1
  let resA ← ProposalAcc.findKeyInVec pPtr appOff (AccountView.keyPtr member)
  let foundA := ProposalAcc.vecFound resA
  let remIdxA := ProposalAcc.vecIdx resA
  let lenA := ProposalAcc.vecLen resA
  let rejOff := appOff + 4 + lenA.toUInt64 * 32
  let resR ← ProposalAcc.findKeyInVec pPtr rejOff (AccountView.keyPtr member)
  let foundR := ProposalAcc.vecFound resR
  let insIdxR := ProposalAcc.vecIdx resR
  let lenR := ProposalAcc.vecLen resR
  SolanaM.require (!foundR) Errors.alreadyRejected

  let canOff := rejOff + 4 + lenR.toUInt64 * 32
  let lenC ← rawLoadU32 (pPtr + canOff)
  let totalEnd := canOff + 4 + lenC.toUInt64 * 32

  let (rejOff', totalEnd') ←
    if foundA then
      removeKeyAt pPtr appOff totalEnd remIdxA lenA
      pure (rejOff - 32, totalEnd - 32)
    else
      pure (rejOff, totalEnd)

  insertKeyAt pPtr rejOff' totalEnd' insIdxR lenR (AccountView.keyPtr member) pLen
  let newLenR := lenR + 1

  let nVoters ← MultisigAcc.countWithPermission multisig msBumpOff 2
  let threshold ← rawLoadU16 (msPtr + MultisigAcc.offThreshold)
  let cutoff := nVoters - threshold.toUInt32 + 1
  if newLenR ≥ cutoff then
    let now ← getClockTimestamp
    rawStoreU8  (pPtr + ProposalAcc.offStatus) ProposalAcc.statusRejected
    rawStoreU64 (pPtr + ProposalAcc.offTs) now

/-- `proposal_cancel` / `proposal_cancel_v2`
    Accounts: 0. `multisig`, 1. `member` (signer), 2. `proposal` (writable)
-/
@[noinline] def proposalCancel (a0 : AccountView) (progId : Ptr) : SolanaM Unit := do
  let multisig := a0
  let member ← AccountView.nextCursor multisig
  let proposal ← AccountView.nextCursor member
  AccountView.requireNonDup multisig
  AccountView.requireSigner member
  AccountView.requireNonDup proposal
  AccountView.requireWritable proposal

  let msBumpOff ← MultisigAcc.validateAndBumpOff multisig progId
  let msPtr := AccountView.dataPtr multisig
  let propBumpOff ← ProposalAcc.validateAndBumpOff proposal (AccountView.keyPtr multisig) progId
  let pPtr := AccountView.dataPtr proposal
  let pLen ← AccountView.dataLen proposal

  let (isMem, _, mask) ← MultisigAcc.findMember multisig msBumpOff (AccountView.keyPtr member)
  SolanaM.require isMem Errors.notAMember
  SolanaM.require ((mask &&& 2) != 0) Errors.unauthorized

  let st ← rawLoadU8 (pPtr + ProposalAcc.offStatus)
  SolanaM.require (st == ProposalAcc.statusApproved) Errors.invalidProposalStatus

  let appOff := propBumpOff + 1
  let lenA ← rawLoadU32 (pPtr + appOff)
  let rejOff := appOff + 4 + lenA.toUInt64 * 32
  let lenR ← rawLoadU32 (pPtr + rejOff)
  let canOff := rejOff + 4 + lenR.toUInt64 * 32
  let resC ← ProposalAcc.findKeyInVec pPtr canOff (AccountView.keyPtr member)
  let foundC := ProposalAcc.vecFound resC
  let insIdxC := ProposalAcc.vecIdx resC
  let lenC := ProposalAcc.vecLen resC
  SolanaM.require (!foundC) Errors.alreadyCancelled

  let totalEnd := canOff + 4 + lenC.toUInt64 * 32
  insertKeyAt pPtr canOff totalEnd insIdxC lenC (AccountView.keyPtr member) pLen
  let newLenC := lenC + 1
  let threshold ← rawLoadU16 (msPtr + MultisigAcc.offThreshold)
  if newLenC ≥ threshold.toUInt32 then
    let now ← getClockTimestamp
    rawStoreU8  (pPtr + ProposalAcc.offStatus) ProposalAcc.statusCancelled
    rawStoreU64 (pPtr + ProposalAcc.offTs) now

end LeanMultisig.Geppetto.ProposalIx
