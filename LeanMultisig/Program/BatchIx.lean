/-
  LeanMultisig.Program.BatchIx
  Extension handlers for Squads v4 Batches:
  - `batch_create`
  - `batch_add_transaction`
  - `batch_execute_transaction`
  - `batch_accounts_close`
  - `vault_batch_transaction_account_close`
-/
import LeanSVM
import LeanMultisig.Wire.Discriminators
import LeanMultisig.Wire.Errors
import LeanMultisig.Wire.Seeds
import LeanMultisig.Wire.Borsh
import LeanMultisig.Program.Accounts
import LeanMultisig.Program.Helpers
import LeanMultisig.Program.VaultIx

namespace LeanMultisig.Program.BatchIx

open LeanSVM
open LeanMultisig.Wire
open LeanMultisig.Program.Accounts
open LeanMultisig.Program.Helpers
open LeanMultisig.Program.VaultIx

/-! `Batch` account layout (`91` bytes). -/
namespace BatchAcc
abbrev offDisc     : UInt64 := 0
abbrev offMultisig : UInt64 := 8
abbrev offCreator  : UInt64 := 40
abbrev offIndex    : UInt64 := 72
abbrev offBump     : UInt64 := 80
abbrev offVaultIdx : UInt64 := 81
abbrev offVaultBmp : UInt64 := 82
abbrev offSize     : UInt64 := 83
abbrev offExecIdx  : UInt64 := 87
abbrev spaceSize   : UInt64 := 91
end BatchAcc

/-! `VaultBatchTransaction` account layout. -/
namespace BatchTxAcc
abbrev offDisc       : UInt64 := 0
abbrev offBump       : UInt64 := 8
abbrev offEphemLen   : UInt64 := 9
abbrev offEphemBumps : UInt64 := 13
end BatchTxAcc

/-- `"batch_transaction"` (17 bytes LE): `8 + 8 + 1`. -/
abbrev tagBatchTx0 : UInt64 := 0x72745f6863746162
abbrev tagBatchTx1 : UInt64 := 0x6f69746361736e61
abbrev tagBatchTx2 : UInt8  := 0x6e

@[noinline] private def findBatchTxBump
    (expectedKeyPtr multisigKeyPtr : Ptr) (batchIdx : UInt64) (txSubIdx : UInt32) (progIdPtr : Ptr) : SolanaM UInt8 := do
  let buf ← stackAlloc 256
  rawStoreU64 buf Seeds.tagMultisig
  rawStoreU64 (buf + 8) Seeds.tagTx0
  rawStoreU16 (buf + 16) Seeds.tagTx1
  rawStoreU8  (buf + 18) Seeds.tagTx2
  rawStoreU64 (buf + 19) batchIdx
  rawStoreU64 (buf + 27) tagBatchTx0
  rawStoreU64 (buf + 35) tagBatchTx1
  rawStoreU8  (buf + 43) tagBatchTx2
  rawStoreU32 (buf + 44) txSubIdx
  -- Wait: keep bump at +37? No, put bump at +48 and marker at +49, out at +72, slices at +104!
  -- Actually, use clean non-overlapping offsets:
  -- [0..8] multisig, [8..19] transaction, [19..27] batchIdx, [27..44] batch_transaction, [44..48] txSubIdx, [48] bump, [49..70] marker, [72..104] out, [104..248] 9 slices
  rawStoreU64 (buf + 27) tagBatchTx0
  rawStoreU64 (buf + 35) tagBatchTx1
  rawStoreU8  (buf + 43) tagBatchTx2
  rawStoreU32 (buf + 44) txSubIdx
  Seeds.writePdaMarker (buf + 49)
  let slices := buf + 104
  Seeds.writeShaSlice slices 0 buf 8
  Seeds.writeShaSlice slices 1 multisigKeyPtr 32
  Seeds.writeShaSlice slices 2 (buf + 8) 11
  Seeds.writeShaSlice slices 3 (buf + 19) 8
  Seeds.writeShaSlice slices 4 (buf + 27) 17
  Seeds.writeShaSlice slices 5 (buf + 44) 4
  Seeds.writeShaSlice slices 6 (buf + 48) 1
  Seeds.writeShaSlice slices 7 progIdPtr 32
  Seeds.writeShaSlice slices 8 (buf + 49) 21
  let b ← Seeds.findCanonicalBumpLoop slices 9 (buf + 48) (buf + 72) 255
  let eq ← pubkeyEq expectedKeyPtr (buf + 72)
  SolanaM.require eq Err.invalidSeeds
  return b

@[noinline] private def initBatchTxPda
    (sysProg rentPayer batchTxAcc multisig : AccountView)
    (progId : Ptr) (batchIdx : UInt64) (txSubIdx : UInt32) (space : UInt64) (bump : UInt8) : SolanaM Unit := do
  let sbuf ← stackAlloc 144
  let tagBuf ← stackAlloc 64
  rawStoreU64 tagBuf Seeds.tagMultisig
  rawStoreU64 (tagBuf + 8) Seeds.tagTx0
  rawStoreU16 (tagBuf + 16) Seeds.tagTx1
  rawStoreU8  (tagBuf + 18) Seeds.tagTx2
  rawStoreU64 (tagBuf + 19) batchIdx
  rawStoreU64 (tagBuf + 27) tagBatchTx0
  rawStoreU64 (tagBuf + 35) tagBatchTx1
  rawStoreU8  (tagBuf + 43) tagBatchTx2
  rawStoreU32 (tagBuf + 44) txSubIdx
  rawStoreU8  (tagBuf + 48) bump
  rawStoreU64 sbuf tagBuf
  rawStoreU64 (sbuf + 8) 8
  rawStoreU64 (sbuf + 16) (AccountView.keyPtr multisig)
  rawStoreU64 (sbuf + 24) 32
  rawStoreU64 (sbuf + 32) (tagBuf + 8)
  rawStoreU64 (sbuf + 40) 11
  rawStoreU64 (sbuf + 48) (tagBuf + 19)
  rawStoreU64 (sbuf + 56) 8
  rawStoreU64 (sbuf + 64) (tagBuf + 27)
  rawStoreU64 (sbuf + 72) 17
  rawStoreU64 (sbuf + 80) (tagBuf + 44)
  rawStoreU64 (sbuf + 88) 4
  rawStoreU64 (sbuf + 96) (tagBuf + 48)
  rawStoreU64 (sbuf + 104) 1
  let arr := sbuf + 112
  rawStoreU64 arr sbuf
  rawStoreU64 (arr + 8) 7
  allocateAndAssignPda sysProg rentPayer batchTxAcc progId space arr

@[noinline] private def requireValidBatch (batch : AccountView) (multisigKeyPtr progId : Ptr) : SolanaM UInt64 := do
  let owned ← pubkeyEq (AccountView.ownerPtr batch) progId
  SolanaM.require owned Errors.illegalAccountOwner
  let dlen ← AccountView.dataLen batch
  SolanaM.require (dlen ≥ BatchAcc.spaceSize) Err.invalidAccountData
  let disc ← AccountView.readDataU64 batch BatchAcc.offDisc
  SolanaM.require (disc == Discriminators.accBatch) Err.invalidAccountData
  let bPtr := AccountView.dataPtr batch
  let eqMs ← pubkeyEq (bPtr + BatchAcc.offMultisig) multisigKeyPtr
  SolanaM.require eqMs Errors.transactionForAnotherMultisig
  let batchIdx ← rawLoadU64 (bPtr + BatchAcc.offIndex)
  let batchBump ← rawLoadU8 (bPtr + BatchAcc.offBump)
  Seeds.verifyTransactionPda (AccountView.keyPtr batch) multisigKeyPtr progId batchIdx batchBump
  return batchIdx

/-- `batch_create`
    Accounts: `multisig` (mut), `batch` (mut PDA), `creator` (signer), `rent_payer` (signer, mut), `system_program`
    Args: `vault_index: u8`, `memo: Option<String>`
-/
@[noinline] def batchCreate (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  let multisig := a0
  let batch ← AccountView.nextCursor multisig
  let creator ← AccountView.nextCursor batch
  let rentPayerRaw ← AccountView.nextCursor creator
  let sysProg ← AccountView.nextCursor rentPayerRaw
  let rentPayer ← AccountView.resolveDup rentPayerRaw 2 creator
  AccountView.requireNonDup multisig
  AccountView.requireWritable multisig
  AccountView.requireNonDup batch
  AccountView.requireWritable batch
  AccountView.requireSigner creator
  AccountView.requireSigner rentPayer
  AccountView.requireWritable rentPayer

  let msBumpOff ← MultisigAcc.validateAndBumpOff multisig progId
  let msPtr := AccountView.dataPtr multisig
  let (isMem, _, mask) ← MultisigAcc.findMember multisig msBumpOff (AccountView.keyPtr creator)
  SolanaM.require isMem Errors.notAMember
  SolanaM.require ((mask &&& 1) != 0) Errors.unauthorized

  let (vaultIndex, off1) ← Borsh.readU8 ixPtr ixLen 8
  let offEnd ← Borsh.skipOptionString ixPtr ixLen off1
  SolanaM.require (offEnd == ixLen) Err.borshIoError
  let curTxIdx ← rawLoadU64 (msPtr + MultisigAcc.offTxIndex)
  let newTxIdx := curTxIdx + 1
  rawStoreU64 (msPtr + MultisigAcc.offTxIndex) newTxIdx

  let batchBump ← findTxBump (AccountView.keyPtr batch) (AccountView.keyPtr multisig) newTxIdx progId
  let vaultBump ← findVaultBump (AccountView.keyPtr multisig) progId vaultIndex

  let curLen ← AccountView.dataLen batch
  SolanaM.require (curLen == 0) Err.accountAlreadyInitialized
  let sysOwned ← isZero32 (AccountView.ownerPtr batch)
  SolanaM.require sysOwned Errors.illegalAccountOwner
  initVaultTxPda sysProg rentPayer batch multisig progId newTxIdx BatchAcc.spaceSize batchBump

  let bPtr := AccountView.dataPtr batch
  rawStoreU64 (bPtr + BatchAcc.offDisc) Discriminators.accBatch
  pubkeyCopy (bPtr + BatchAcc.offMultisig) (AccountView.keyPtr multisig)
  pubkeyCopy (bPtr + BatchAcc.offCreator) (AccountView.keyPtr creator)
  rawStoreU64 (bPtr + BatchAcc.offIndex) newTxIdx
  rawStoreU8  (bPtr + BatchAcc.offBump) batchBump
  rawStoreU8  (bPtr + BatchAcc.offVaultIdx) vaultIndex
  rawStoreU8  (bPtr + BatchAcc.offVaultBmp) vaultBump
  rawStoreU32 (bPtr + BatchAcc.offSize) 0
  rawStoreU32 (bPtr + BatchAcc.offExecIdx) 0

/-- `batch_add_transaction`
    Accounts: `multisig`, `proposal`, `batch` (mut), `transaction` (mut PDA), `member` (signer), `rent_payer` (signer, mut), `system_program`
    Args: `ephemeral_signers: u8`, `transaction_message: Vec<u8>`
-/
@[noinline] def batchAddTransaction (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  let multisig := a0
  let proposal ← AccountView.nextCursor multisig
  let batch ← AccountView.nextCursor proposal
  let txAcc ← AccountView.nextCursor batch
  let member ← AccountView.nextCursor txAcc
  let rentPayerRaw ← AccountView.nextCursor member
  let sysProg ← AccountView.nextCursor rentPayerRaw
  let rentPayer ← AccountView.resolveDup rentPayerRaw 4 member
  AccountView.requireNonDup multisig
  AccountView.requireNonDup proposal
  AccountView.requireNonDup batch
  AccountView.requireWritable batch
  AccountView.requireNonDup txAcc
  AccountView.requireWritable txAcc
  AccountView.requireSigner member
  AccountView.requireSigner rentPayer
  AccountView.requireWritable rentPayer

  let msBumpOff ← MultisigAcc.validateAndBumpOff multisig progId
  let _propBumpOff ← ProposalAcc.validateAndBumpOff proposal (AccountView.keyPtr multisig) progId
  let propPtr := AccountView.dataPtr proposal
  let batchIdx ← requireValidBatch batch (AccountView.keyPtr multisig) progId
  let bPtr := AccountView.dataPtr batch
  let propTxIdx ← rawLoadU64 (propPtr + ProposalAcc.offTxIndex)
  SolanaM.require (batchIdx == propTxIdx) Errors.transactionNotMatchingProposal

  let (isMem, _, mask) ← MultisigAcc.findMember multisig msBumpOff (AccountView.keyPtr member)
  SolanaM.require isMem Errors.notAMember
  SolanaM.require ((mask &&& 1) != 0) Errors.unauthorized
  let isCreator ← pubkeyEq (AccountView.keyPtr member) (bPtr + BatchAcc.offCreator)
  SolanaM.require isCreator Errors.unauthorized
  let st ← rawLoadU8 (propPtr + ProposalAcc.offStatus)
  SolanaM.require (st == ProposalAcc.statusDraft) Errors.invalidProposalStatus

  let (ephemSigners, off1) ← Borsh.readU8 ixPtr ixLen 8
  SolanaM.require (ephemSigners ≤ 4) Errors.invalidInstructionArgs
  let (msgLen, off2) ← Borsh.readU32 ixPtr ixLen off1
  SolanaM.require (off2 + msgLen.toUInt64 == ixLen) Err.borshIoError
  let msgPtr := ixPtr + off2
  let vaultMsgSize ← measureVaultTxMsg msgPtr msgLen.toUInt64

  let curSize ← rawLoadU32 (bPtr + BatchAcc.offSize)
  let newSize := curSize + 1
  rawStoreU32 (bPtr + BatchAcc.offSize) newSize

  let txBump ← findBatchTxBump (AccountView.keyPtr txAcc) (AccountView.keyPtr multisig) batchIdx newSize progId
  let space : UInt64 := BatchTxAcc.offEphemBumps + ephemSigners.toUInt64 + vaultMsgSize
  let curLen ← AccountView.dataLen txAcc
  SolanaM.require (curLen == 0) Err.accountAlreadyInitialized
  let sysOwned ← isZero32 (AccountView.ownerPtr txAcc)
  SolanaM.require sysOwned Errors.illegalAccountOwner
  initBatchTxPda sysProg rentPayer txAcc multisig progId batchIdx newSize space txBump

  let txPtr := AccountView.dataPtr txAcc
  rawStoreU64 (txPtr + BatchTxAcc.offDisc) Discriminators.accVaultBatchTransaction
  rawStoreU8  (txPtr + BatchTxAcc.offBump) txBump
  rawStoreU32 (txPtr + BatchTxAcc.offEphemLen) ephemSigners.toUInt32
  deriveEphemBumps (AccountView.keyPtr batch) progId (txPtr + BatchTxAcc.offEphemBumps) ephemSigners
  writeVaultTxMsg (txPtr + BatchTxAcc.offEphemBumps + ephemSigners.toUInt64) msgPtr

@[noinline] def batchExecuteTransaction (input a0 : AccountView) (progId : Ptr) : SolanaM Unit := do
  let allAccsPtr ← stackAlloc 288
  let sbuf ← stackAlloc 480
  let tagBuf ← stackAlloc 48
  let cpiBuf ← stackAlloc 2368
  let pdaKeysPtr := cpiBuf
  let ebuf := cpiBuf + 160
  let totalAccs ← Input.numAccounts input
  SolanaM.require (totalAccs ≥ 5) Err.notEnoughAccountKeys
  let multisig := a0
  let member ← AccountView.nextCursor multisig
  let proposal ← AccountView.nextCursor member
  let batch ← AccountView.nextCursor proposal
  let txAcc ← AccountView.nextCursor batch
  AccountView.requireNonDup multisig
  AccountView.requireSigner member
  AccountView.requireNonDup proposal
  AccountView.requireWritable proposal
  AccountView.requireNonDup batch
  AccountView.requireWritable batch
  AccountView.requireNonDup txAcc

  let msBumpOff ← MultisigAcc.validateAndBumpOff multisig progId
  let msPtr := AccountView.dataPtr multisig
  let _propBumpOff ← ProposalAcc.validateAndBumpOff proposal (AccountView.keyPtr multisig) progId
  let propPtr := AccountView.dataPtr proposal
  let batchIdx ← requireValidBatch batch (AccountView.keyPtr multisig) progId
  let bPtr := AccountView.dataPtr batch
  let propTxIdx ← rawLoadU64 (propPtr + ProposalAcc.offTxIndex)
  SolanaM.require (batchIdx == propTxIdx) Errors.transactionNotMatchingProposal

  let (isMem, _, mask) ← MultisigAcc.findMember multisig msBumpOff (AccountView.keyPtr member)
  SolanaM.require isMem Errors.notAMember
  SolanaM.require ((mask &&& 4) != 0) Errors.unauthorized

  let st ← rawLoadU8 (propPtr + ProposalAcc.offStatus)
  SolanaM.require (st == ProposalAcc.statusApproved) Errors.invalidProposalStatus
  let approvedTs ← rawLoadU64 (propPtr + ProposalAcc.offTs)
  let timeLock ← rawLoadU32 (msPtr + MultisigAcc.offTimeLock)
  let now ← getClockTimestamp
  SolanaM.require (i64Ge now approvedTs && now - approvedTs ≥ timeLock.toUInt64) Errors.timeLockNotReleased

  let batchSize ← rawLoadU32 (bPtr + BatchAcc.offSize)
  let execIdx ← rawLoadU32 (bPtr + BatchAcc.offExecIdx)
  SolanaM.require (execIdx < batchSize) Errors.invalidTransactionIndex
  let nextExecIdx := execIdx + 1
  let _ ← findBatchTxBump (AccountView.keyPtr txAcc) (AccountView.keyPtr multisig) batchIdx nextExecIdx progId

  let txOwned ← pubkeyEq (AccountView.ownerPtr txAcc) progId
  SolanaM.require txOwned Errors.illegalAccountOwner
  let txLen ← AccountView.dataLen txAcc
  SolanaM.require (txLen ≥ BatchTxAcc.offEphemBumps + 15) Err.invalidAccountData
  let txDisc ← AccountView.readDataU64 txAcc BatchTxAcc.offDisc
  SolanaM.require (txDisc == Discriminators.accVaultBatchTransaction) Err.invalidAccountData
  let txPtr := AccountView.dataPtr txAcc

  let ephemLen ← rawLoadU32 (txPtr + BatchTxAcc.offEphemLen)
  SolanaM.require (ephemLen ≤ 4) Err.invalidAccountData
  let msgOff := BatchTxAcc.offEphemBumps + ephemLen.toUInt64
  let (numSigners, off1) ← Borsh.readU8 txPtr txLen msgOff
  let (numWritableSigned, off2) ← Borsh.readU8 txPtr txLen off1
  let (numWritableUnsigned, off3) ← Borsh.readU8 txPtr txLen off2
  let (numKeysU32, off4) ← Borsh.readU32 txPtr txLen off3
  let numKeys := numKeysU32.toUInt64
  let keysEnd := off4 + numKeys * 32
  SolanaM.require (keysEnd ≤ txLen) Errors.invalidTransactionMessage
  let (numIxsU32, off6) ← Borsh.readU32 txPtr txLen keysEnd
  let lookupsCountOff ← skipCompiledIxs txPtr txLen off6 numIxsU32.toUInt64
  let (numLookupsU32, lookupsOff) ← Borsh.readU32 txPtr txLen lookupsCountOff
  let numLookups := numLookupsU32.toUInt64
  let (totalWritableLookups, totalReadonlyLookups) ← countLookupsLoop txPtr txLen lookupsOff numLookups 0 0

  let numRem := totalAccs - 5
  SolanaM.require (totalAccs ≤ 36) Errors.invalidNumberOfAccounts
  SolanaM.require (numRem == numLookups + numKeys + totalWritableLookups + totalReadonlyLookups) Errors.invalidNumberOfAccounts
  collectAllAccs a0 0 totalAccs allAccsPtr
  let lutAccsPtr := allAccsPtr + 40
  let msgAccsPtr := lutAccsPtr + numLookups * 8
  let numMsgAccs := numRem - numLookups
  if numLookups > 0 then
    verifyLookupsLoop txPtr txLen lookupsOff 0 numLookups lutAccsPtr msgAccsPtr numKeys (numKeys + totalWritableLookups)

  let vaultIndex ← rawLoadU8 (bPtr + BatchAcc.offVaultIdx)
  let vaultBump ← rawLoadU8 (bPtr + BatchAcc.offVaultBmp)
  deriveVaultKeyWithBump (AccountView.keyPtr multisig) progId pdaKeysPtr vaultIndex vaultBump
  rawStoreU64 tagBuf Seeds.tagMultisig
  rawStoreU32 (tagBuf + 8) Seeds.tagVault0
  rawStoreU8  (tagBuf + 12) Seeds.tagVault1
  rawStoreU8  (tagBuf + 13) vaultIndex
  rawStoreU8  (tagBuf + 14) vaultBump
  rawStoreU64 sbuf tagBuf
  rawStoreU64 (sbuf + 8) 8
  rawStoreU64 (sbuf + 16) (AccountView.keyPtr multisig)
  rawStoreU64 (sbuf + 24) 32
  rawStoreU64 (sbuf + 32) (tagBuf + 8)
  rawStoreU64 (sbuf + 40) 5
  rawStoreU64 (sbuf + 48) (tagBuf + 13)
  rawStoreU64 (sbuf + 56) 1
  rawStoreU64 (sbuf + 64) (tagBuf + 14)
  rawStoreU64 (sbuf + 72) 1
  let signersArrPtr := sbuf + 400
  rawStoreU64 signersArrPtr sbuf
  rawStoreU64 (signersArrPtr + 8) 5
  if ephemLen > 0 then
    rawStoreU64 (tagBuf + 24) tagEphem0
    rawStoreU64 (tagBuf + 32) tagEphem1
    writeEphemSignersLoop (txPtr + BatchTxAcc.offEphemBumps) (AccountView.keyPtr batch) progId pdaKeysPtr sbuf tagBuf ebuf 0 ephemLen.toUInt64

  -- C1: Bind all resolved static accounts, writability, and signer privileges before CPI
  validateMsgAccounts (txPtr + off4) msgAccsPtr pdaKeysPtr numKeys totalWritableLookups numMsgAccs (1 + ephemLen.toUInt64) numSigners numWritableSigned numWritableUnsigned 0

  -- Update execution state before CPI (prevents self-CPI reentrancy)
  rawStoreU32 (bPtr + BatchAcc.offExecIdx) nextExecIdx
  if nextExecIdx == batchSize then
    rawStoreU8 (propPtr + ProposalAcc.offStatus) ProposalAcc.statusExecuted
    rawStoreU64 (propPtr + ProposalAcc.offTs) now

  execCompiledIxs txPtr txLen off6 numIxsU32.toUInt64 numKeys totalWritableLookups numSigners numWritableSigned numWritableUnsigned msgAccsPtr numMsgAccs (1 + ephemLen.toUInt64) (AccountView.keyPtr proposal) (AccountView.keyPtr multisig) (AccountView.keyPtr batch) (AccountView.keyPtr txAcc) signersArrPtr cpiBuf

/-- `vault_batch_transaction_account_close`
    Accounts: `multisig`, `proposal`, `batch` (mut), `transaction` (mut, last in batch), `rent_collector` (mut), `system_program`
-/
@[noinline] def vaultBatchTransactionAccountClose (a0 : AccountView) (progId : Ptr) : SolanaM Unit := do
  let multisig := a0
  let proposal ← AccountView.nextCursor multisig
  let batch ← AccountView.nextCursor proposal
  let txAcc ← AccountView.nextCursor batch
  let rentCollector ← AccountView.nextCursor txAcc
  AccountView.requireNonDup multisig
  AccountView.requireNonDup proposal
  AccountView.requireNonDup batch
  AccountView.requireWritable batch
  AccountView.requireNonDup txAcc
  AccountView.requireWritable txAcc
  AccountView.requireNonDup rentCollector
  AccountView.requireWritable rentCollector

  let _msBumpOff ← MultisigAcc.validateAndBumpOff multisig progId
  let msPtr := AccountView.dataPtr multisig
  let rcTag ← rawLoadU8 (msPtr + MultisigAcc.offRentCollectorTag)
  SolanaM.require (rcTag == 1) Errors.rentReclamationDisabled
  let rcEq ← pubkeyEq (AccountView.keyPtr rentCollector) (msPtr + 95)
  SolanaM.require rcEq Errors.invalidAccount

  let _propBumpOff ← ProposalAcc.validateAndBumpOff proposal (AccountView.keyPtr multisig) progId
  let propPtr := AccountView.dataPtr proposal
  let batchIdx ← requireValidBatch batch (AccountView.keyPtr multisig) progId
  let bPtr := AccountView.dataPtr batch
  let propTxIdx ← rawLoadU64 (propPtr + ProposalAcc.offTxIndex)
  SolanaM.require (batchIdx == propTxIdx) Errors.transactionNotMatchingProposal

  let staleIdx ← rawLoadU64 (msPtr + MultisigAcc.offStaleTxIndex)
  let isStale := batchIdx ≤ staleIdx
  let st ← rawLoadU8 (propPtr + ProposalAcc.offStatus)
  let canClose :=
    if st == ProposalAcc.statusRejected || st == ProposalAcc.statusExecuted || st == ProposalAcc.statusCancelled then
      true
    else if st == ProposalAcc.statusDraft || st == ProposalAcc.statusActive then
      isStale
    else
      false -- Approved / Executing batches cannot be closed
  SolanaM.require canClose Errors.invalidProposalStatus

  let batchSize ← rawLoadU32 (bPtr + BatchAcc.offSize)
  SolanaM.require (batchSize > 0) Errors.invalidTransactionIndex
  let _ ← findBatchTxBump (AccountView.keyPtr txAcc) (AccountView.keyPtr multisig) batchIdx batchSize progId
  let txOwned ← pubkeyEq (AccountView.ownerPtr txAcc) progId
  SolanaM.require txOwned Errors.illegalAccountOwner
  let txDisc ← AccountView.readDataU64 txAcc BatchTxAcc.offDisc
  SolanaM.require (txDisc == Discriminators.accVaultBatchTransaction) Err.invalidAccountData

  rawStoreU32 (bPtr + BatchAcc.offSize) (batchSize - 1)
  closeAccount txAcc rentCollector

/-- `batch_accounts_close`
    Accounts: `multisig`, `proposal` (mut), `batch` (mut), `rent_collector` (mut), `system_program`
-/
@[noinline] def batchAccountsClose (a0 : AccountView) (progId : Ptr) : SolanaM Unit := do
  let multisig := a0
  let proposal ← AccountView.nextCursor multisig
  let batch ← AccountView.nextCursor proposal
  let rentCollector ← AccountView.nextCursor batch
  AccountView.requireNonDup multisig
  AccountView.requireNonDup proposal
  AccountView.requireWritable proposal
  AccountView.requireNonDup batch
  AccountView.requireWritable batch
  AccountView.requireNonDup rentCollector
  AccountView.requireWritable rentCollector

  let _msBumpOff ← MultisigAcc.validateAndBumpOff multisig progId
  let msPtr := AccountView.dataPtr multisig
  let rcTag ← rawLoadU8 (msPtr + MultisigAcc.offRentCollectorTag)
  SolanaM.require (rcTag == 1) Errors.rentReclamationDisabled
  let rcEq ← pubkeyEq (AccountView.keyPtr rentCollector) (msPtr + 95)
  SolanaM.require rcEq Errors.invalidAccount

  let batchIdx ← requireValidBatch batch (AccountView.keyPtr multisig) progId
  let bPtr := AccountView.dataPtr batch
  let staleIdx ← rawLoadU64 (msPtr + MultisigAcc.offStaleTxIndex)
  let isStale := batchIdx ≤ staleIdx
  let batchSize ← rawLoadU32 (bPtr + BatchAcc.offSize)
  SolanaM.require (batchSize == 0) Errors.batchNotEmpty

  let _ ← Seeds.findCanonicalProposalBump (AccountView.keyPtr proposal) (AccountView.keyPtr multisig) progId batchIdx
  let propLen ← AccountView.dataLen proposal
  if propLen == 0 then
    SolanaM.require isStale Errors.invalidProposalStatus
  else
    let _propBumpOff ← ProposalAcc.validateAndBumpOff proposal (AccountView.keyPtr multisig) progId
    let propPtr := AccountView.dataPtr proposal
    let propTxIdx ← rawLoadU64 (propPtr + ProposalAcc.offTxIndex)
    SolanaM.require (batchIdx == propTxIdx) Errors.transactionNotMatchingProposal
    let st ← rawLoadU8 (propPtr + ProposalAcc.offStatus)
    let canClose :=
      if st == ProposalAcc.statusRejected || st == ProposalAcc.statusExecuted || st == ProposalAcc.statusCancelled then
        true
      else if st == ProposalAcc.statusDraft || st == ProposalAcc.statusActive then
        isStale
      else
        false -- Approved / Executing batches cannot be closed
    SolanaM.require canClose Errors.invalidProposalStatus
    closeAccount proposal rentCollector

  closeAccount batch rentCollector

end LeanMultisig.Program.BatchIx
