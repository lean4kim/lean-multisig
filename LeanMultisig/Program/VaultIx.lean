/-
  LeanMultisig.Program.VaultIx
  On-chain sBPF handlers for:
  - `vault_transaction_create`
  - `vault_transaction_execute` (arbitrary CPI signed by Vault PDA)
-/
import LeanSVM
import LeanMultisig.Wire.Discriminators
import LeanMultisig.Wire.Errors
import LeanMultisig.Wire.Seeds
import LeanMultisig.Wire.Borsh
import LeanMultisig.Program.Accounts
import LeanMultisig.Program.Helpers

namespace LeanMultisig.Program.VaultIx

open LeanSVM
open LeanSVM.CPI
open LeanMultisig.Wire
open LeanMultisig.Program.Accounts
open LeanMultisig.Program.Helpers

private def findTxBumpLoop (expectedKeyPtr multisigKeyPtr progIdPtr buf : Ptr) (b : UInt8) : SolanaM UInt8 := do
  rawStoreU8 (buf + 27) b
  let outPtr := buf + 56
  let slices := buf + 88
  let rc ← sha256 slices 7 outPtr
  SolanaM.require (rc == 0) Errors.invalidAccount
  let eq ← pubkeyEq expectedKeyPtr outPtr
  if eq then return b
  if h : b == 0 then SolanaM.fail Err.invalidSeeds
  else findTxBumpLoop expectedKeyPtr multisigKeyPtr progIdPtr buf (b - 1)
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

@[noinline] private def findTxBump (expectedKeyPtr multisigKeyPtr : Ptr) (txIdx : UInt64) (progIdPtr : Ptr) : SolanaM UInt8 := do
  let buf ← stackAlloc 200
  rawStoreU64 buf Seeds.tagMultisig
  rawStoreU64 (buf + 8)  Seeds.tagTx0
  rawStoreU16 (buf + 16) Seeds.tagTx1
  rawStoreU8  (buf + 18) Seeds.tagTx2
  rawStoreU64 (buf + 19) txIdx
  Seeds.writePdaMarker (buf + 28)
  let slices := buf + 88
  Seeds.writeShaSlice slices 0 buf 8
  Seeds.writeShaSlice slices 1 multisigKeyPtr 32
  Seeds.writeShaSlice slices 2 (buf + 8) 11
  Seeds.writeShaSlice slices 3 (buf + 19) 8
  Seeds.writeShaSlice slices 4 (buf + 27) 1
  Seeds.writeShaSlice slices 5 progIdPtr 32
  Seeds.writeShaSlice slices 6 (buf + 28) 21
  findTxBumpLoop expectedKeyPtr multisigKeyPtr progIdPtr buf 255

private def findVaultBumpLoop (multisigKeyPtr progIdPtr buf : Ptr) (b : UInt8) : SolanaM (UInt8 × Ptr) := do
  rawStoreU8 (buf + 14) b
  let outPtr := buf + 40
  let slices := buf + 72
  let rc ← sha256 slices 7 outPtr
  -- First bump whose sha256 digest is valid (off-curve check delegated to runtime on CPI)
  if rc == 0 then
    return (b, outPtr)
  if h : b == 0 then SolanaM.fail Err.invalidSeeds
  else findVaultBumpLoop multisigKeyPtr progIdPtr buf (b - 1)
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

@[noinline] private def findVaultBump (multisigKeyPtr progIdPtr : Ptr) (vaultIndex : UInt8) : SolanaM UInt8 := do
  let vbuf ← stackAlloc 184
  rawStoreU64 vbuf Seeds.tagMultisig
  rawStoreU32 (vbuf + 8) Seeds.tagVault0
  rawStoreU8  (vbuf + 12) Seeds.tagVault1
  rawStoreU8  (vbuf + 13) vaultIndex
  Seeds.writePdaMarker (vbuf + 15)
  let vslices := vbuf + 72
  Seeds.writeShaSlice vslices 0 vbuf 8
  Seeds.writeShaSlice vslices 1 multisigKeyPtr 32
  Seeds.writeShaSlice vslices 2 (vbuf + 8) 5
  Seeds.writeShaSlice vslices 3 (vbuf + 13) 1
  Seeds.writeShaSlice vslices 4 (vbuf + 14) 1
  Seeds.writeShaSlice vslices 5 progIdPtr 32
  Seeds.writeShaSlice vslices 6 (vbuf + 15) 21
  let (vaultBump, _) ← findVaultBumpLoop multisigKeyPtr progIdPtr vbuf 255
  return vaultBump

@[noinline] private def initVaultTxPda
    (sysProg rentPayer txAcc multisig : AccountView)
    (progId : Ptr) (newTxIdx space : UInt64) (txBump : UInt8) : SolanaM Unit := do
  let sbuf ← stackAlloc 96
  let tagBuf ← stackAlloc 32
  rawStoreU64 tagBuf Seeds.tagMultisig
  rawStoreU64 (tagBuf + 8) Seeds.tagTx0
  rawStoreU16 (tagBuf + 16) Seeds.tagTx1
  rawStoreU8  (tagBuf + 18) Seeds.tagTx2
  rawStoreU64 (tagBuf + 19) newTxIdx
  rawStoreU8  (tagBuf + 27) txBump
  let signersArr ← writePdaSigner5 sbuf tagBuf 8 (AccountView.keyPtr multisig) 32 (tagBuf + 8) 11 (tagBuf + 19) 8 (tagBuf + 27) 1
  allocateAndAssignPda sysProg rentPayer txAcc progId space signersArr

/-- `vault_transaction_create`
    Accounts:
      0. `multisig` (writable)
      1. `transaction` (writable PDA)
      2. `creator` (signer)
      3. `rent_payer` (signer, writable)
      4. `system_program`
    Args (after 8B disc):
      `vault_index: u8`, `ephemeral_signers: u8`, `transaction_message: Vec<u8>`, `memo: Option<String>`
-/
@[noinline] def vaultTransactionCreate (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  let multisig := a0
  let txAcc ← AccountView.nextCursor multisig
  let creator ← AccountView.nextCursor txAcc
  let rentPayerRaw ← AccountView.nextCursor creator
  let sysProg ← AccountView.nextCursor rentPayerRaw
  let rentPayer ← AccountView.resolveDup rentPayerRaw 2 creator
  AccountView.requireNonDup multisig
  AccountView.requireWritable multisig
  AccountView.requireNonDup txAcc
  AccountView.requireWritable txAcc
  AccountView.requireSigner creator
  AccountView.requireSigner rentPayer
  AccountView.requireWritable rentPayer

  let msBumpOff ← MultisigAcc.validateAndBumpOff multisig progId
  let msPtr := AccountView.dataPtr multisig
  let (isMem, _, mask) ← MultisigAcc.findMember multisig msBumpOff (AccountView.keyPtr creator)
  SolanaM.require isMem Errors.notAMember
  SolanaM.require ((mask &&& 1) != 0) Errors.unauthorized

  let (vaultIndex, off1) ← Borsh.readU8 ixPtr ixLen 8
  let (ephemSigners, off2) ← Borsh.readU8 ixPtr ixLen off1
  SolanaM.require (ephemSigners == 0) Errors.invalidInstructionArgs -- Core v1: 0 ephemeral signers
  let (msgLen, off3) ← Borsh.readU32 ixPtr ixLen off2
  SolanaM.require (off3 + msgLen.toUInt64 ≤ ixLen) Err.borshIoError
  let msgPtr := ixPtr + off3

  let curTxIdx ← rawLoadU64 (msPtr + MultisigAcc.offTxIndex)
  let newTxIdx := curTxIdx + 1
  rawStoreU64 (msPtr + MultisigAcc.offTxIndex) newTxIdx

  let txBump ← findTxBump (AccountView.keyPtr txAcc) (AccountView.keyPtr multisig) newTxIdx progId
  let vaultBump ← findVaultBump (AccountView.keyPtr multisig) progId vaultIndex

  -- VaultTransaction layout: 8(disc) + 32(ms) + 32(creator) + 8(idx) + 1(bump) + 1(vIdx) + 1(vBump) + 4(ephemLen=0) + msgLen
  let space : UInt64 := 87 + msgLen.toUInt64
  let curLen ← AccountView.dataLen txAcc
  if curLen == 0 then
    initVaultTxPda sysProg rentPayer txAcc multisig progId newTxIdx space txBump
  else
    SolanaM.require (curLen ≥ space) Err.accountDataTooSmall

  let txPtr := AccountView.dataPtr txAcc
  rawStoreU64 (txPtr + VaultTxAcc.offDisc) Discriminators.accVaultTransaction
  pubkeyCopy (txPtr + VaultTxAcc.offMultisig) (AccountView.keyPtr multisig)
  pubkeyCopy (txPtr + VaultTxAcc.offCreator) (AccountView.keyPtr creator)
  rawStoreU64 (txPtr + VaultTxAcc.offIndex) newTxIdx
  rawStoreU8  (txPtr + VaultTxAcc.offBump) txBump
  rawStoreU8  (txPtr + VaultTxAcc.offVaultIndex) vaultIndex
  rawStoreU32 (txPtr + VaultTxAcc.offEphemLen) 0
  copyFwd (txPtr + VaultTxAcc.offEphemBumps) msgPtr msgLen.toUInt64 0
  rawStoreU8  (txPtr + VaultTxAcc.offVaultBump) vaultBump

/-- Collect all `totalAccs` `AccountView`s into `allAccsPtr`, resolving duplicate stubs (`dup != 0xFF`)
    to the canonical `AccountView` at `allAccs[dup]`. -/
@[noinline] private def collectAllAccs (cursor : Ptr) (idx count : UInt64) (allAccsPtr : Ptr) : SolanaM Unit := do
  if h : idx < count then
    let dup ← rawLoadU8 cursor
    let resolved ←
      if dup == ABI.nonDupMarker then
        pure cursor
      else
        SolanaM.require (dup.toUInt64 < idx) Err.invalidAccountData
        rawLoadU64 (allAccsPtr + dup.toUInt64 * 8)
    rawStoreU64 (allAccsPtr + idx * 8) resolved
    let next ← AccountView.nextCursor cursor
    collectAllAccs next (idx + 1) count allAccsPtr
  else
    return ()
termination_by count.toNat - idx.toNat
decreasing_by
  have hlt : idx.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hsz : count.toNat < UInt64.size := count.toBitVec.isLt
  have hszVal : UInt64.size = 18446744073709551616 := rfl
  have hadd : (idx + 1).toNat = idx.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Build `SolAccountMeta` (`16` bytes each) and `SolAccountInfo` (`56` bytes each) for a compiled instruction. -/
@[noinline] private def buildCpiAccounts
    (ixAccIdxsPtr : Ptr) (numIxAccs : UInt64)
    (numSigners numWritableSigned numReadonlySigned numWritableUnsigned : UInt8)
    (remAccsPtr : Ptr) (numRem : UInt64)
    (protPropKeyPtr protMsKeyPtr protTxKeyPtr : Ptr)
    (metasPtr infosPtr : Ptr) (i : UInt64) : SolanaM Unit := do
  if h : i < numIxAccs then
    let accIdx ← rawLoadU8 (ixAccIdxsPtr + i)
    SolanaM.require (accIdx.toUInt64 < numRem) Errors.invalidNumberOfAccounts
    let acc ← rawLoadU64 (remAccsPtr + accIdx.toUInt64 * 8)
    let isSigner : UInt8 := if accIdx < numSigners then 1 else 0
    let isWritable : UInt8 :=
      if accIdx < numSigners then
        if accIdx < numWritableSigned then 1 else 0
      else
        let unsignedIdx := accIdx - numSigners
        if unsignedIdx < numWritableUnsigned then 1 else 0
    if isWritable == 1 then
      let accKey := AccountView.keyPtr acc
      let eqP ← pubkeyEq accKey protPropKeyPtr
      SolanaM.require (!eqP) Errors.protectedAccount
      let eqM ← pubkeyEq accKey protMsKeyPtr
      SolanaM.require (!eqM) Errors.protectedAccount
      let eqT ← pubkeyEq accKey protTxKeyPtr
      SolanaM.require (!eqT) Errors.protectedAccount
    let _ := numReadonlySigned
    writeMeta (metasPtr + i * 16) acc isWritable isSigner
    writeAccountInfo (infosPtr + i * 56) acc
    buildCpiAccounts ixAccIdxsPtr numIxAccs numSigners numWritableSigned numReadonlySigned numWritableUnsigned remAccsPtr numRem protPropKeyPtr protMsKeyPtr protTxKeyPtr metasPtr infosPtr (i + 1)
  else
    return ()
termination_by numIxAccs.toNat - i.toNat
decreasing_by
  have hlt : i.toNat < numIxAccs.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hsz : numIxAccs.toNat < UInt64.size := numIxAccs.toBitVec.isLt
  have hszVal : UInt64.size = 18446744073709551616 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Execute all compiled instructions in `VaultTransactionMessage` sequentially using caller-allocated `cpiBuf`. -/
@[noinline] private def execCompiledIxs
    (txPtr txLen : Ptr) (off rem : UInt64)
    (numSigners numWritableSigned numReadonlySigned numWritableUnsigned : UInt8)
    (remAccsPtr : Ptr) (numRem : UInt64)
    (protPropKeyPtr protMsKeyPtr protTxKeyPtr signersArrPtr cpiBuf : Ptr) : SolanaM Unit := do
  if h : rem == 0 then return ()
  else
    -- CompiledInstruction: program_id_index(u8), account_indexes(SmallVec<u8, u8>), data(SmallVec<u16, u8>)
    let (progAccIdx, off1) ← Borsh.readU8 txPtr txLen off
    SolanaM.require (progAccIdx.toUInt64 < numRem) Errors.invalidNumberOfAccounts
    let progAcc ← rawLoadU64 (remAccsPtr + progAccIdx.toUInt64 * 8)
    let (numIxAccsU8, off2) ← Borsh.readU8 txPtr txLen off1
    let numIxAccs := numIxAccsU8.toUInt64
    SolanaM.require (numIxAccs ≤ 32) Errors.invalidNumberOfAccounts
    SolanaM.require (off2 + numIxAccs ≤ txLen) Err.borshIoError
    let ixAccIdxsPtr := txPtr + off2
    let off3 := off2 + numIxAccs
    let (dataLenU16, off4) ← Borsh.readU16 txPtr txLen off3
    let dataLen := dataLenU16.toUInt64
    SolanaM.require (off4 + dataLen ≤ txLen) Err.borshIoError
    let dataPtr := txPtr + off4
    let nextOff := off4 + dataLen

    let metasPtr := cpiBuf + 40
    let infosPtr := cpiBuf + 552
    buildCpiAccounts ixAccIdxsPtr numIxAccs numSigners numWritableSigned numReadonlySigned numWritableUnsigned remAccsPtr numRem protPropKeyPtr protMsKeyPtr protTxKeyPtr metasPtr infosPtr 0
    writeInstruction cpiBuf (AccountView.keyPtr progAcc) metasPtr numIxAccs dataPtr dataLen
    let rc ← sysInvokeSignedC cpiBuf infosPtr numIxAccs signersArrPtr 1
    SolanaM.require (rc == 0) rc

    execCompiledIxs txPtr txLen nextOff (rem - 1) numSigners numWritableSigned numReadonlySigned numWritableUnsigned remAccsPtr numRem protPropKeyPtr protMsKeyPtr protTxKeyPtr signersArrPtr cpiBuf
termination_by rem.toNat
decreasing_by
  have hne : rem ≠ 0 := by intro h0; simp [h0] at h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < rem.toNat := by
    have hnz : rem.toNat ≠ 0 := fun hz => hne (UInt64.toNat_inj.mp (by rw [hz]; rfl))
    omega
  change (rem - 1).toNat < rem.toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]
  omega

private def matchAnyRemAcc (outPtr remAccsPtr : Ptr) (i numRem : UInt64) : SolanaM Bool := do
  if h : i < numRem then
    let acc ← rawLoadU64 (remAccsPtr + i * 8)
    let eq ← pubkeyEq outPtr (AccountView.keyPtr acc)
    if eq then return true
    matchAnyRemAcc outPtr remAccsPtr (i + 1) numRem
  else
    return false
termination_by numRem.toNat - i.toNat
decreasing_by
  have hlt : i.toNat < numRem.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hsz : numRem.toNat < UInt64.size := numRem.toBitVec.isLt
  have hszVal : UInt64.size = 18446744073709551616 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

private def findVaultBumpInRemLoop
    (remAccsPtr numRem : UInt64) (buf : Ptr) (b : UInt8) : SolanaM UInt8 := do
  rawStoreU8 (buf + 14) b
  let outPtr := buf + 40
  let slices := buf + 72
  let rc ← sha256 slices 7 outPtr
  if rc == 0 then
    let matched ← matchAnyRemAcc outPtr remAccsPtr 0 numRem
    if matched then return b
  if h : b == 0 then SolanaM.fail Err.invalidSeeds
  else findVaultBumpInRemLoop remAccsPtr numRem buf (b - 1)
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

@[noinline] private def findVaultBumpForRem
    (multisigKeyPtr progIdPtr remAccsPtr : Ptr) (numRem : UInt64) (vaultIndex startBump : UInt8) : SolanaM UInt8 := do
  let vbuf ← stackAlloc 184
  rawStoreU64 vbuf Seeds.tagMultisig
  rawStoreU32 (vbuf + 8) Seeds.tagVault0
  rawStoreU8  (vbuf + 12) Seeds.tagVault1
  rawStoreU8  (vbuf + 13) vaultIndex
  Seeds.writePdaMarker (vbuf + 15)
  let vslices := vbuf + 72
  Seeds.writeShaSlice vslices 0 vbuf 8
  Seeds.writeShaSlice vslices 1 multisigKeyPtr 32
  Seeds.writeShaSlice vslices 2 (vbuf + 8) 5
  Seeds.writeShaSlice vslices 3 (vbuf + 13) 1
  Seeds.writeShaSlice vslices 4 (vbuf + 14) 1
  Seeds.writeShaSlice vslices 5 progIdPtr 32
  Seeds.writeShaSlice vslices 6 (vbuf + 15) 21
  findVaultBumpInRemLoop remAccsPtr numRem vbuf startBump

/-- `vault_transaction_execute`
    Accounts:
      0. `multisig`
      1. `proposal` (writable)
      2. `transaction` (`VaultTransaction`)
      3. `member` (signer)
      4..N. `remaining_accounts` (accounts referenced by `VaultTransactionMessage.account_keys`)
-/
@[noinline] def vaultTransactionExecute (input a0 : AccountView) (progId : Ptr) : SolanaM Unit := do
  let allAccsPtr ← stackAlloc 288
  let sbuf ← stackAlloc 96
  let tagBuf ← stackAlloc 16
  let cpiBuf ← stackAlloc 2368
  let totalAccs ← Input.numAccounts input
  SolanaM.require (totalAccs ≥ 4) Err.notEnoughAccountKeys
  let multisig := a0
  let proposal ← AccountView.nextCursor multisig
  let txAcc ← AccountView.nextCursor proposal
  let member ← AccountView.nextCursor txAcc
  AccountView.requireNonDup multisig
  AccountView.requireNonDup proposal
  AccountView.requireWritable proposal
  AccountView.requireNonDup txAcc
  AccountView.requireSigner member

  let msBumpOff ← MultisigAcc.validateAndBumpOff multisig progId
  let msPtr := AccountView.dataPtr multisig
  let _propBumpOff ← ProposalAcc.validateAndBumpOff proposal (AccountView.keyPtr multisig) progId
  let propPtr := AccountView.dataPtr proposal

  -- Validate VaultTransaction
  let txOwned ← pubkeyEq (AccountView.ownerPtr txAcc) progId
  SolanaM.require txOwned Errors.illegalAccountOwner
  let txLen ← AccountView.dataLen txAcc
  SolanaM.require (txLen ≥ VaultTxAcc.offEphemBumps + 4) Err.invalidAccountData
  let txDisc ← AccountView.readDataU64 txAcc VaultTxAcc.offDisc
  SolanaM.require (txDisc == Discriminators.accVaultTransaction) Err.invalidAccountData
  let txPtr := AccountView.dataPtr txAcc
  let txMsEq ← pubkeyEq (txPtr + VaultTxAcc.offMultisig) (AccountView.keyPtr multisig)
  SolanaM.require txMsEq Errors.transactionForAnotherMultisig
  let txIdx ← rawLoadU64 (txPtr + VaultTxAcc.offIndex)
  let propTxIdx ← rawLoadU64 (propPtr + ProposalAcc.offTxIndex)
  SolanaM.require (txIdx == propTxIdx) Errors.transactionNotMatchingProposal

  -- Member must have Execute permission
  let (isMem, _, mask) ← MultisigAcc.findMember multisig msBumpOff (AccountView.keyPtr member)
  SolanaM.require isMem Errors.notAMember
  SolanaM.require ((mask &&& 4) != 0) Errors.unauthorized

  -- Proposal must be Approved and time_lock released (Squads v4 allows stale vault txs if already approved)
  let st ← rawLoadU8 (propPtr + ProposalAcc.offStatus)
  SolanaM.require (st == ProposalAcc.statusApproved) Errors.invalidProposalStatus
  let approvedTs ← rawLoadU64 (propPtr + ProposalAcc.offTs)
  let timeLock ← rawLoadU32 (msPtr + MultisigAcc.offTimeLock)
  let now ← getClockTimestamp
  SolanaM.require (now ≥ approvedTs && now - approvedTs ≥ timeLock.toUInt64) Errors.timeLockNotReleased

  -- Parse `VaultTransactionMessage` starting after `ephemeral_signer_bumps`
  let ephemLen ← rawLoadU32 (txPtr + VaultTxAcc.offEphemLen)
  let msgOff := VaultTxAcc.offEphemBumps + ephemLen.toUInt64
  let (numSigners, off1) ← Borsh.readU8 txPtr txLen msgOff
  let (numWritableSigned, off2) ← Borsh.readU8 txPtr txLen off1
  let (numReadonlySigned, off3) ← Borsh.readU8 txPtr txLen off2
  let (numWritableUnsigned, off4) ← Borsh.readU8 txPtr txLen off3
  let (numKeysU8, off5) ← Borsh.readU8 txPtr txLen off4
  let numKeys := numKeysU8.toUInt64
  let keysEnd := off5 + numKeys * 32
  SolanaM.require (keysEnd ≤ txLen) Errors.invalidTransactionMessage
  let (numIxsU8, off6) ← Borsh.readU8 txPtr txLen keysEnd

  -- Collect all accounts (resolving any duplicate stubs) and slice remaining_accounts = allAccs[4..]
  let numRem := totalAccs - 4
  SolanaM.require (totalAccs ≤ 36) Errors.invalidNumberOfAccounts
  SolanaM.require (numRem ≥ numKeys) Errors.invalidNumberOfAccounts
  collectAllAccs a0 0 totalAccs allAccsPtr
  let remAccsPtr := allAccsPtr + 32

  -- Build Vault PDA signer seeds: `["multisig", multisig_key, "vault", vault_index, vault_bump]`
  let vaultIndex ← rawLoadU8 (txPtr + VaultTxAcc.offVaultIndex)
  let storedVaultBump ← rawLoadU8 (txPtr + VaultTxAcc.offVaultBump)
  let vaultBump ← findVaultBumpForRem (AccountView.keyPtr multisig) progId remAccsPtr numRem vaultIndex storedVaultBump
  rawStoreU64 tagBuf Seeds.tagMultisig
  rawStoreU32 (tagBuf + 8) Seeds.tagVault0
  rawStoreU8  (tagBuf + 12) Seeds.tagVault1
  rawStoreU8  (tagBuf + 13) vaultIndex
  rawStoreU8  (tagBuf + 14) vaultBump
  let signersArrPtr ← writePdaSigner5 sbuf tagBuf 8 (AccountView.keyPtr multisig) 32 (tagBuf + 8) 5 (tagBuf + 13) 1 (tagBuf + 14) 1

  -- Execute all compiled instructions using hoisted stack CPI buffer (40B ix + 32*16B metas + 32*56B infos)
  execCompiledIxs txPtr txLen off6 numIxsU8.toUInt64 numSigners numWritableSigned numReadonlySigned numWritableUnsigned remAccsPtr numRem (AccountView.keyPtr proposal) (AccountView.keyPtr multisig) (AccountView.keyPtr txAcc) signersArrPtr cpiBuf

  -- Mark proposal Executed
  rawStoreU8 (propPtr + ProposalAcc.offStatus) ProposalAcc.statusExecuted
  rawStoreU64 (propPtr + ProposalAcc.offTs) now

/-- `vault_transaction_accounts_close`
    Accounts:
      0. `multisig`
      1. `proposal` (writable)
      2. `transaction` (writable `VaultTransaction`)
      3. `rent_collector` (writable)
      4. `system_program`
-/
@[noinline] def vaultTransactionAccountsClose (a0 : AccountView) (progId : Ptr) : SolanaM Unit := do
  let multisig := a0
  let proposal ← AccountView.nextCursor multisig
  let txAcc ← AccountView.nextCursor proposal
  let rentCollector ← AccountView.nextCursor txAcc
  AccountView.requireNonDup multisig
  AccountView.requireNonDup proposal
  AccountView.requireWritable proposal
  AccountView.requireNonDup txAcc
  AccountView.requireWritable txAcc
  AccountView.requireNonDup rentCollector
  AccountView.requireWritable rentCollector

  let _ ← MultisigAcc.validateAndBumpOff multisig progId
  let msPtr := AccountView.dataPtr multisig
  let rcTag ← rawLoadU8 (msPtr + MultisigAcc.offRentCollectorTag)
  SolanaM.require (rcTag == 1) Errors.rentReclamationDisabled
  let rcEq ← pubkeyEq (AccountView.keyPtr rentCollector) (msPtr + 95)
  SolanaM.require rcEq Errors.invalidRentCollector

  -- Validate VaultTransaction
  let txOwned ← pubkeyEq (AccountView.ownerPtr txAcc) progId
  SolanaM.require txOwned Errors.illegalAccountOwner
  let txLen ← AccountView.dataLen txAcc
  SolanaM.require (txLen ≥ VaultTxAcc.offEphemBumps + 4) Err.invalidAccountData
  let txDisc ← AccountView.readDataU64 txAcc VaultTxAcc.offDisc
  SolanaM.require (txDisc == Discriminators.accVaultTransaction) Err.invalidAccountData
  let txPtr := AccountView.dataPtr txAcc
  let txMsEq ← pubkeyEq (txPtr + VaultTxAcc.offMultisig) (AccountView.keyPtr multisig)
  SolanaM.require txMsEq Errors.transactionForAnotherMultisig
  let txIdx ← rawLoadU64 (txPtr + VaultTxAcc.offIndex)
  let staleIdx ← rawLoadU64 (msPtr + MultisigAcc.offStaleTxIndex)
  let isStale := txIdx ≤ staleIdx

  let propLen ← AccountView.dataLen proposal
  if propLen == 0 then
    SolanaM.require isStale Errors.invalidProposalStatus
  else
    let _ ← ProposalAcc.validateAndBumpOff proposal (AccountView.keyPtr multisig) progId
    let propPtr := AccountView.dataPtr proposal
    let propIdx ← rawLoadU64 (propPtr + ProposalAcc.offTxIndex)
    SolanaM.require (propIdx == txIdx) Errors.transactionNotMatchingProposal
    let st ← rawLoadU8 (propPtr + ProposalAcc.offStatus)
    let canClose :=
      if st == ProposalAcc.statusRejected || st == ProposalAcc.statusExecuted || st == ProposalAcc.statusCancelled then
        true
      else if st == ProposalAcc.statusDraft || st == ProposalAcc.statusActive then
        isStale
      else
        false -- Approved / Executing VaultTransactions cannot be closed
    SolanaM.require canClose Errors.invalidProposalStatus
    closeAccount proposal rentCollector

  closeAccount txAcc rentCollector

end LeanMultisig.Program.VaultIx
