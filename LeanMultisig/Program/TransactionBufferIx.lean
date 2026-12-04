/-
  LeanMultisig.Program.TransactionBufferIx
  Extension handlers for Squads v4 Transaction Buffers:
  - `transaction_buffer_create`
  - `transaction_buffer_extend`
  - `transaction_buffer_close`
  - `vault_transaction_create_from_buffer`
-/
import LeanSVM
import LeanMultisig.Wire.Discriminators
import LeanMultisig.Wire.Errors
import LeanMultisig.Wire.Seeds
import LeanMultisig.Wire.Borsh
import LeanMultisig.Program.Accounts
import LeanMultisig.Program.Helpers
import LeanMultisig.Program.VaultIx
import LeanMultisig.Effects.Init
import LeanMultisig.Effects.Close

namespace LeanMultisig.Program.TransactionBufferIx

open LeanSVM
open LeanMultisig.Wire
open LeanMultisig.Program.Accounts
open LeanMultisig.Program.Helpers
open LeanMultisig.Program.VaultIx
open LeanMultisig.Effects.Init
open LeanMultisig.Effects.Close

abbrev MAX_BUFFER_SIZE : UInt64 := 10128

/-! `TransactionBuffer` account layout. -/
namespace TxBufAcc
abbrev offDisc      : UInt64 := 0
abbrev offMultisig  : UInt64 := 8
abbrev offCreator   : UInt64 := 40
abbrev offBufIdx    : UInt64 := 72
abbrev offVaultIdx  : UInt64 := 73
abbrev offFinalHash : UInt64 := 74
abbrev offFinalSize : UInt64 := 106
abbrev offBufLen    : UInt64 := 108
abbrev offBufData   : UInt64 := 112
end TxBufAcc

/-- `"transaction_buffer"` (18 bytes LE): `8 + 8 + 2`. -/
abbrev tagTxBuf0 : UInt64 := 0x746361736e617274
abbrev tagTxBuf1 : UInt64 := 0x666675625f6e6f69
abbrev tagTxBuf2 : UInt16 := 0x7265

@[noinline] private def findTxBufBump
    (expectedKeyPtr multisigKeyPtr creatorKeyPtr : Ptr) (bufIdx : UInt8) (progIdPtr : Ptr) : SolanaM UInt8 := do
  let buf ← stackAlloc 224
  rawStoreU64 buf Seeds.tagMultisig
  rawStoreU64 (buf + 8) tagTxBuf0
  rawStoreU64 (buf + 16) tagTxBuf1
  rawStoreU16 (buf + 24) tagTxBuf2
  rawStoreU8  (buf + 26) bufIdx
  Seeds.writePdaMarker (buf + 28)
  let outPtr := buf + 56
  let slices := buf + 88
  Seeds.writeShaSlice slices 0 buf 8
  Seeds.writeShaSlice slices 1 multisigKeyPtr 32
  Seeds.writeShaSlice slices 2 (buf + 8) 18
  Seeds.writeShaSlice slices 3 creatorKeyPtr 32
  Seeds.writeShaSlice slices 4 (buf + 26) 1
  Seeds.writeShaSlice slices 5 (buf + 27) 1
  Seeds.writeShaSlice slices 6 progIdPtr 32
  Seeds.writeShaSlice slices 7 (buf + 28) 21
  let b ← Seeds.findCanonicalBumpLoop slices 8 (buf + 27) outPtr 255
  let eq ← pubkeyEq expectedKeyPtr outPtr
  SolanaM.require eq Err.invalidSeeds
  return b

@[noinline] private def verifyTxBufPda
    (expectedKeyPtr multisigKeyPtr creatorKeyPtr : Ptr) (bufIdx : UInt8) (progIdPtr : Ptr) : SolanaM UInt8 := do
  let buf ← stackAlloc 224
  rawStoreU64 buf Seeds.tagMultisig
  rawStoreU64 (buf + 8) tagTxBuf0
  rawStoreU64 (buf + 16) tagTxBuf1
  rawStoreU16 (buf + 24) tagTxBuf2
  rawStoreU8  (buf + 26) bufIdx
  Seeds.writePdaMarker (buf + 28)
  let outPtr := buf + 56
  let slices := buf + 88
  Seeds.writeShaSlice slices 0 buf 8
  Seeds.writeShaSlice slices 1 multisigKeyPtr 32
  Seeds.writeShaSlice slices 2 (buf + 8) 18
  Seeds.writeShaSlice slices 3 creatorKeyPtr 32
  Seeds.writeShaSlice slices 4 (buf + 26) 1
  Seeds.writeShaSlice slices 5 (buf + 27) 1
  Seeds.writeShaSlice slices 6 progIdPtr 32
  Seeds.writeShaSlice slices 7 (buf + 28) 21
  Seeds.findMatchingBumpLoop slices 8 (buf + 27) outPtr expectedKeyPtr 255

@[noinline] private def initTxBufPda
    (sysProg rentPayer bufAcc multisig creator : AccountView)
    (bufIdx : UInt8) (progId : Ptr) (space : UInt64) (bump : UInt8) : SolanaM Unit := do
  let sbuf ← stackAlloc 128
  let tagBuf ← stackAlloc 32
  rawStoreU64 tagBuf Seeds.tagMultisig
  rawStoreU64 (tagBuf + 8) tagTxBuf0
  rawStoreU64 (tagBuf + 16) tagTxBuf1
  rawStoreU16 (tagBuf + 24) tagTxBuf2
  rawStoreU8  (tagBuf + 26) bufIdx
  rawStoreU8  (tagBuf + 27) bump
  let signersArr ← writePdaSigner6 sbuf tagBuf 8 (AccountView.keyPtr multisig) 32 (tagBuf + 8) 18 (AccountView.keyPtr creator) 32 (tagBuf + 26) 1 (tagBuf + 27) 1
  allocateAndAssignPda sysProg rentPayer bufAcc progId space signersArr

@[noinline] private def requireValidTxBuf
    (bufAcc : AccountView) (multisigKeyPtr creatorKeyPtr progId : Ptr) : SolanaM Unit := do
  let owned ← pubkeyEq (AccountView.ownerPtr bufAcc) progId
  SolanaM.require owned Errors.illegalAccountOwner
  let dlen ← AccountView.dataLen bufAcc
  SolanaM.require (dlen ≥ TxBufAcc.offBufData) Err.invalidAccountData
  let disc ← AccountView.readDataU64 bufAcc TxBufAcc.offDisc
  SolanaM.require (disc == Discriminators.accTransactionBuffer) Err.invalidAccountData
  let bPtr := AccountView.dataPtr bufAcc
  let eqMs ← pubkeyEq (bPtr + TxBufAcc.offMultisig) multisigKeyPtr
  SolanaM.require eqMs Errors.invalidAccount
  let eqCr ← pubkeyEq (bPtr + TxBufAcc.offCreator) creatorKeyPtr
  SolanaM.require eqCr Errors.unauthorized
  let finalSizeU16 ← rawLoadU16 (bPtr + TxBufAcc.offFinalSize)
  let bufLenU32 ← rawLoadU32 (bPtr + TxBufAcc.offBufLen)
  let finalSize := finalSizeU16.toUInt64
  let bufLen := bufLenU32.toUInt64
  SolanaM.require (finalSize ≤ MAX_BUFFER_SIZE) Errors.finalBufferSizeExceeded
  SolanaM.require (bufLen ≤ finalSize) Errors.finalBufferSizeExceeded
  SolanaM.require (TxBufAcc.offBufData + finalSize ≤ dlen) Err.invalidAccountData
  let bufIdx ← rawLoadU8 (bPtr + TxBufAcc.offBufIdx)
  let _ ← verifyTxBufPda (AccountView.keyPtr bufAcc) multisigKeyPtr creatorKeyPtr bufIdx progId

/-- `transaction_buffer_create`
    Accounts: `multisig`, `transaction_buffer` (mut PDA), `creator` (signer), `rent_payer` (signer, mut), `system_program`
    Args: `buffer_index: u8`, `vault_index: u8`, `final_buffer_hash: [u8; 32]`, `final_buffer_size: u16`, `buffer: Vec<u8>`
-/
@[noinline] def transactionBufferCreate (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  let multisig := a0
  let bufAcc ← AccountView.nextCursor multisig
  let creator ← AccountView.nextCursor bufAcc
  let rentPayerRaw ← AccountView.nextCursor creator
  let sysProg ← AccountView.nextCursor rentPayerRaw
  let rentPayer ← AccountView.resolveDup rentPayerRaw 2 creator
  AccountView.requireNonDup multisig
  AccountView.requireNonDup bufAcc
  AccountView.requireWritable bufAcc
  AccountView.requireSigner creator
  AccountView.requireSigner rentPayer
  AccountView.requireWritable rentPayer

  let msBumpOff ← MultisigAcc.validateAndBumpOff multisig progId
  let (isMem, _, mask) ← MultisigAcc.findMember multisig msBumpOff (AccountView.keyPtr creator)
  SolanaM.require isMem Errors.notAMember
  SolanaM.require ((mask &&& 1) != 0) Errors.unauthorized

  let (bufIdx, off1) ← Borsh.readU8 ixPtr ixLen 8
  let (vaultIdx, off2) ← Borsh.readU8 ixPtr ixLen off1
  let (hashPtr, off3) ← Borsh.readPubkeyPtr ixPtr ixLen off2
  let (finalSizeU16, off4) ← Borsh.readU16 ixPtr ixLen off3
  let finalSize := finalSizeU16.toUInt64
  SolanaM.require (finalSize ≤ MAX_BUFFER_SIZE) Errors.finalBufferSizeExceeded
  let (initLenU32, off5) ← Borsh.readU32 ixPtr ixLen off4
  let initLen := initLenU32.toUInt64
  SolanaM.require (initLen ≤ finalSize) Errors.finalBufferSizeExceeded
  SolanaM.require (off5 + initLen == ixLen) Err.borshIoError

  let bump ← findTxBufBump (AccountView.keyPtr bufAcc) (AccountView.keyPtr multisig) (AccountView.keyPtr creator) bufIdx progId
  let space := TxBufAcc.offBufData + finalSize
  let curLen ← AccountView.dataLen bufAcc
  SolanaM.require (curLen == 0) Err.accountAlreadyInitialized
  let sysOwned ← isZero32 (AccountView.ownerPtr bufAcc)
  SolanaM.require sysOwned Errors.illegalAccountOwner
  initTxBufPda sysProg rentPayer bufAcc multisig creator bufIdx progId space bump

  let bPtr := AccountView.dataPtr bufAcc
  rawStoreU64 (bPtr + TxBufAcc.offDisc) Discriminators.accTransactionBuffer
  pubkeyCopy (bPtr + TxBufAcc.offMultisig) (AccountView.keyPtr multisig)
  pubkeyCopy (bPtr + TxBufAcc.offCreator) (AccountView.keyPtr creator)
  rawStoreU8  (bPtr + TxBufAcc.offBufIdx) bufIdx
  rawStoreU8  (bPtr + TxBufAcc.offVaultIdx) vaultIdx
  pubkeyCopy (bPtr + TxBufAcc.offFinalHash) hashPtr
  rawStoreU16 (bPtr + TxBufAcc.offFinalSize) finalSizeU16
  rawStoreU32 (bPtr + TxBufAcc.offBufLen) initLenU32
  copyFwd (bPtr + TxBufAcc.offBufData) (ixPtr + off5) initLen 0

/-- `transaction_buffer_extend`
    Accounts: `multisig`, `transaction_buffer` (mut), `creator` (signer)
    Args: `buffer: Vec<u8>`
-/
@[noinline] def transactionBufferExtend (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  let multisig := a0
  let bufAcc ← AccountView.nextCursor multisig
  let creator ← AccountView.nextCursor bufAcc
  AccountView.requireNonDup multisig
  AccountView.requireNonDup bufAcc
  AccountView.requireWritable bufAcc
  AccountView.requireSigner creator

  let msBumpOff ← MultisigAcc.validateAndBumpOff multisig progId
  let (isMem, _, mask) ← MultisigAcc.findMember multisig msBumpOff (AccountView.keyPtr creator)
  SolanaM.require isMem Errors.notAMember
  SolanaM.require ((mask &&& 1) != 0) Errors.unauthorized

  requireValidTxBuf bufAcc (AccountView.keyPtr multisig) (AccountView.keyPtr creator) progId
  let bPtr := AccountView.dataPtr bufAcc
  let finalSizeU16 ← rawLoadU16 (bPtr + TxBufAcc.offFinalSize)
  let curBufLenU32 ← rawLoadU32 (bPtr + TxBufAcc.offBufLen)
  let finalSize := finalSizeU16.toUInt64
  let curBufLen := curBufLenU32.toUInt64
  SolanaM.require (curBufLen ≤ finalSize) Errors.finalBufferSizeExceeded

  let (extLenU32, off1) ← Borsh.readU32 ixPtr ixLen 8
  let extLen := extLenU32.toUInt64
  SolanaM.require (off1 + extLen == ixLen) Err.borshIoError
  SolanaM.require (extLen ≤ finalSize - curBufLen) Errors.finalBufferSizeExceeded

  copyFwd (bPtr + TxBufAcc.offBufData + curBufLen) (ixPtr + off1) extLen 0
  rawStoreU32 (bPtr + TxBufAcc.offBufLen) (curBufLenU32 + extLenU32)

/-- `transaction_buffer_close`
    Accounts: `multisig`, `transaction_buffer` (mut), `creator` (signer, mut)
-/
@[noinline] def transactionBufferClose (a0 : AccountView) (progId : Ptr) : SolanaM Unit := do
  let multisig := a0
  let bufAcc ← AccountView.nextCursor multisig
  let creator ← AccountView.nextCursor bufAcc
  AccountView.requireNonDup multisig
  AccountView.requireNonDup bufAcc
  AccountView.requireWritable bufAcc
  AccountView.requireSigner creator
  AccountView.requireWritable creator

  let _msBumpOff ← MultisigAcc.validateAndBumpOff multisig progId
  requireValidTxBuf bufAcc (AccountView.keyPtr multisig) (AccountView.keyPtr creator) progId
  closeAccount bufAcc creator

/-- `vault_transaction_create_from_buffer`
    Accounts:
      0. `multisig` (mut)
      1. `transaction` (mut PDA)
      2. `creator` (signer)
      3. `rent_payer` (signer, mut)
      4. `system_program`
      5. `transaction_buffer` (mut, closed to creator2)
      6. `creator2` (signer, mut, == creator)
    Args: `VaultTransactionCreateArgs` (`transaction_message` must be 6 zero bytes)
-/
@[noinline] def vaultTransactionCreateFromBuffer (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  let hashBuf ← stackAlloc 48
  let multisig := a0
  let txAcc ← AccountView.nextCursor multisig
  let creator ← AccountView.nextCursor txAcc
  let rentPayerRaw ← AccountView.nextCursor creator
  let sysProg ← AccountView.nextCursor rentPayerRaw
  let bufAcc ← AccountView.nextCursor sysProg
  let creator2Raw ← AccountView.nextCursor bufAcc
  let rentPayer ← AccountView.resolveDup rentPayerRaw 2 creator
  let creator2 ← AccountView.resolveDup creator2Raw 2 creator
  let creator2Eq ← pubkeyEq (AccountView.keyPtr creator2) (AccountView.keyPtr creator)
  SolanaM.require creator2Eq Errors.unauthorized
  AccountView.requireNonDup multisig
  AccountView.requireWritable multisig
  AccountView.requireNonDup txAcc
  AccountView.requireWritable txAcc
  AccountView.requireSigner creator
  AccountView.requireSigner rentPayer
  AccountView.requireWritable rentPayer
  AccountView.requireNonDup bufAcc
  AccountView.requireWritable bufAcc
  AccountView.requireWritable creator2

  let msBumpOff ← MultisigAcc.validateAndBumpOff multisig progId
  let msPtr := AccountView.dataPtr multisig
  let (isMem, _, mask) ← MultisigAcc.findMember multisig msBumpOff (AccountView.keyPtr creator)
  SolanaM.require isMem Errors.notAMember
  SolanaM.require ((mask &&& 1) != 0) Errors.unauthorized

  let (vaultIndex, off1) ← Borsh.readU8 ixPtr ixLen 8
  let (ephemSigners, off2) ← Borsh.readU8 ixPtr ixLen off1
  SolanaM.require (ephemSigners ≤ 4) Errors.invalidInstructionArgs
  let (argMsgLen, off3) ← Borsh.readU32 ixPtr ixLen off2
  SolanaM.require (argMsgLen == 6 && off3 + 6 ≤ ixLen) Errors.invalidInstructionArgs
  let ph0 ← rawLoadU32 (ixPtr + off3)
  let ph1 ← rawLoadU16 (ixPtr + off3 + 4)
  SolanaM.require (ph0 == 0 && ph1 == 0) Errors.invalidInstructionArgs
  let offEnd ← Borsh.skipOptionString ixPtr ixLen (off3 + 6)
  SolanaM.require (offEnd == ixLen) Err.borshIoError

  requireValidTxBuf bufAcc (AccountView.keyPtr multisig) (AccountView.keyPtr creator) progId
  let bPtr := AccountView.dataPtr bufAcc
  let storedVaultIdx ← rawLoadU8 (bPtr + TxBufAcc.offVaultIdx)
  SolanaM.require (vaultIndex == storedVaultIdx) Errors.invalidInstructionArgs
  let finalSizeU16 ← rawLoadU16 (bPtr + TxBufAcc.offFinalSize)
  let bufLenU32 ← rawLoadU32 (bPtr + TxBufAcc.offBufLen)
  SolanaM.require (bufLenU32.toUInt64 == finalSizeU16.toUInt64) Errors.finalBufferSizeMismatch
  let msgPtr := bPtr + TxBufAcc.offBufData
  let msgLen := bufLenU32.toUInt64

  -- Verify sha256(buffer) == final_buffer_hash
  let slices := hashBuf
  let outHash := hashBuf + 16
  Seeds.writeShaSlice slices 0 msgPtr msgLen
  let hrc ← sha256 slices 1 outHash
  SolanaM.require (hrc == 0) Errors.invalidAccount
  let hashEq ← pubkeyEq outHash (bPtr + TxBufAcc.offFinalHash)
  SolanaM.require hashEq Errors.finalBufferHashMismatch

  let vaultMsgSize ← measureVaultTxMsg msgPtr msgLen
  let curTxIdx ← rawLoadU64 (msPtr + MultisigAcc.offTxIndex)
  let newTxIdx := curTxIdx + 1
  rawStoreU64 (msPtr + MultisigAcc.offTxIndex) newTxIdx

  let txBump ← findTxBump (AccountView.keyPtr txAcc) (AccountView.keyPtr multisig) newTxIdx progId
  let vaultBump ← findVaultBump (AccountView.keyPtr multisig) progId vaultIndex
  let space : UInt64 := 87 + ephemSigners.toUInt64 + vaultMsgSize
  let curLen ← AccountView.dataLen txAcc
  SolanaM.require (curLen == 0) Err.accountAlreadyInitialized
  let sysOwned ← isZero32 (AccountView.ownerPtr txAcc)
  SolanaM.require sysOwned Errors.illegalAccountOwner
  initVaultTxPda sysProg rentPayer txAcc multisig progId newTxIdx space txBump

  let txPtr := AccountView.dataPtr txAcc
  rawStoreU64 (txPtr + VaultTxAcc.offDisc) Discriminators.accVaultTransaction
  pubkeyCopy (txPtr + VaultTxAcc.offMultisig) (AccountView.keyPtr multisig)
  pubkeyCopy (txPtr + VaultTxAcc.offCreator) (AccountView.keyPtr creator)
  rawStoreU64 (txPtr + VaultTxAcc.offIndex) newTxIdx
  rawStoreU8  (txPtr + VaultTxAcc.offBump) txBump
  rawStoreU8  (txPtr + VaultTxAcc.offVaultIndex) vaultIndex
  rawStoreU32 (txPtr + VaultTxAcc.offEphemLen) ephemSigners.toUInt32
  deriveEphemBumps (AccountView.keyPtr txAcc) progId (txPtr + VaultTxAcc.offEphemBumps) ephemSigners
  writeVaultTxMsg (txPtr + VaultTxAcc.offEphemBumps + ephemSigners.toUInt64) msgPtr
  rawStoreU8  (txPtr + VaultTxAcc.offVaultBump) vaultBump

  closeAccount bufAcc creator2

end LeanMultisig.Program.TransactionBufferIx
