/-
  LeanMultisig.Program.VaultIx
  On-chain sBPF handlers for:
  - `vault_transaction_create`
  - `vault_transaction_execute` (arbitrary CPI signed by Vault PDA)
-/
import LeanSVM
import Geppetto
import LeanMultisig.Wire.Discriminators
import LeanMultisig.Wire.Errors
import LeanMultisig.Wire.Seeds
import LeanMultisig.Wire.Borsh
import LeanMultisig.Geppetto.Accounts
import LeanMultisig.Geppetto.Helpers

namespace LeanMultisig.Geppetto.VaultIx

open LeanSVM
open LeanSVM.CPI
open LeanMultisig.Wire
open LeanMultisig.Geppetto.Accounts
open LeanMultisig.Geppetto.Helpers

@[noinline] def findTxBump (expectedKeyPtr multisigKeyPtr : Ptr) (txIdx : UInt64) (progIdPtr : Ptr) : SolanaM UInt8 :=
  Seeds.findCanonicalTransactionBump expectedKeyPtr multisigKeyPtr progIdPtr txIdx

@[noinline] def findVaultBump (multisigKeyPtr progIdPtr : Ptr) (vaultIndex : UInt8) : SolanaM UInt8 :=
  Seeds.deriveCanonicalVaultBump multisigKeyPtr progIdPtr vaultIndex

@[noinline] def initVaultTxPda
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
/- Measure `VaultTransactionMessage` size from `TransactionMessage` (SmallVec format) -/
private def measureIxsLoop (msgPtr msgLen srcOff rem accSize : UInt64) : SolanaM (UInt64 × UInt64) := do
  if h : rem == 0 then
    return (srcOff, accSize)
  else
    let (_, o1) ← Borsh.readU8 msgPtr msgLen srcOff -- program_id_index
    let (nAccs, o2) ← Borsh.readU8 msgPtr msgLen o1
    SolanaM.require (nAccs ≤ 32) Errors.invalidTransactionMessage
    let o3 := o2 + nAccs.toUInt64
    SolanaM.require (o3 ≤ msgLen) Errors.invalidTransactionMessage
    let (dLen, o4) ← Borsh.readU16 msgPtr msgLen o3
    let o5 := o4 + dLen.toUInt64
    SolanaM.require (o5 ≤ msgLen) Errors.invalidTransactionMessage
    let ixSize : UInt64 := 1 + 4 + nAccs.toUInt64 + 4 + dLen.toUInt64
    measureIxsLoop msgPtr msgLen o5 (rem - 1) (accSize + ixSize)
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

private def validateIxAccIdxsLoop (msgPtr o2 i nAccs totalMsgAccs : UInt64) : SolanaM Unit := do
  if h : i < nAccs then
    let idx ← rawLoadU8 (msgPtr + o2 + i)
    SolanaM.require (idx.toUInt64 < totalMsgAccs) Errors.invalidTransactionMessage
    validateIxAccIdxsLoop msgPtr o2 (i + 1) nAccs totalMsgAccs
  else
    return ()
termination_by nAccs.toNat - i.toNat
decreasing_by
  have hlt : i.toNat < nAccs.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hsz : nAccs.toNat < UInt64.size := nAccs.toBitVec.isLt
  have hszVal : UInt64.size = 18446744073709551616 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

private def validateIxsLoop (msgPtr srcOff rem totalMsgAccs : UInt64) : SolanaM Unit := do
  if h : rem == 0 then
    return ()
  else
    let progIdx ← rawLoadU8 (msgPtr + srcOff)
    SolanaM.require (progIdx.toUInt64 < totalMsgAccs) Errors.invalidTransactionMessage
    let nAccs ← rawLoadU8 (msgPtr + srcOff + 1)
    let o2 := srcOff + 2
    validateIxAccIdxsLoop msgPtr o2 0 nAccs.toUInt64 totalMsgAccs
    let o3 := o2 + nAccs.toUInt64
    let dLen ← rawLoadU16 (msgPtr + o3)
    validateIxsLoop msgPtr (o3 + 2 + dLen.toUInt64) (rem - 1) totalMsgAccs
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

private def measureLookupsLoop (msgPtr msgLen srcOff rem accSize accLookupAccs outLookupPtr : UInt64) : SolanaM (UInt64 × UInt64) := do
  if h : rem == 0 then
    rawStoreU64 outLookupPtr accLookupAccs
    return (srcOff, accSize)
  else
    SolanaM.require (srcOff + 32 ≤ msgLen) Errors.invalidTransactionMessage
    let (nW, o1) ← Borsh.readU8 msgPtr msgLen (srcOff + 32)
    let o2 := o1 + nW.toUInt64
    SolanaM.require (o2 ≤ msgLen) Errors.invalidTransactionMessage
    let (nR, o3) ← Borsh.readU8 msgPtr msgLen o2
    let o4 := o3 + nR.toUInt64
    SolanaM.require (o4 ≤ msgLen) Errors.invalidTransactionMessage
    let lkSize : UInt64 := 32 + 4 + nW.toUInt64 + 4 + nR.toUInt64
    measureLookupsLoop msgPtr msgLen o4 (rem - 1) (accSize + lkSize) (accLookupAccs + nW.toUInt64 + nR.toUInt64) outLookupPtr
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

@[noinline] def measureVaultTxMsg (msgPtr msgLen : UInt64) : SolanaM UInt64 := do
  SolanaM.require (3 ≤ msgLen) Errors.invalidTransactionMessage
  let numSigners ← rawLoadU8 msgPtr
  let numWritableSigned ← rawLoadU8 (msgPtr + 1)
  let numWritableUnsigned ← rawLoadU8 (msgPtr + 2)
  let (nKeys, o1) ← Borsh.readU8 msgPtr msgLen 3
  SolanaM.require (numSigners ≤ nKeys) Errors.invalidTransactionMessage
  SolanaM.require (numWritableSigned ≤ numSigners) Errors.invalidTransactionMessage
  SolanaM.require (numWritableUnsigned ≤ nKeys - numSigners) Errors.invalidTransactionMessage
  let o2 := o1 + nKeys.toUInt64 * 32
  SolanaM.require (o2 ≤ msgLen) Errors.invalidTransactionMessage
  let (nIxs, o3) ← Borsh.readU8 msgPtr msgLen o2
  let (o4, ixsSize) ← measureIxsLoop msgPtr msgLen o3 nIxs.toUInt64 0
  let (nLookups, o5) ← Borsh.readU8 msgPtr msgLen o4
  let outLookupPtr ← stackAlloc 8
  let (o6, lookupsSize) ← measureLookupsLoop msgPtr msgLen o5 nLookups.toUInt64 0 0 outLookupPtr
  let totalLookupAccs ← rawLoadU64 outLookupPtr
  SolanaM.require (o6 == msgLen) Errors.invalidTransactionMessage
  let totalMsgAccs := nKeys.toUInt64 + totalLookupAccs
  SolanaM.require (nLookups.toUInt64 + totalMsgAccs ≤ 32) Errors.invalidTransactionMessage
  validateIxsLoop msgPtr o3 nIxs.toUInt64 totalMsgAccs
  return 3 + 4 + nKeys.toUInt64 * 32 + 4 + ixsSize + 4 + lookupsSize

private def writeIxsLoop (dstPtr : Ptr) (dstOff : UInt64) (msgPtr : Ptr) (srcOff rem : UInt64) : SolanaM (UInt64 × UInt64) := do
  if h : rem == 0 then
    return (dstOff, srcOff)
  else
    let progIdx ← rawLoadU8 (msgPtr + srcOff)
    rawStoreU8 (dstPtr + dstOff) progIdx
    let nAccs ← rawLoadU8 (msgPtr + srcOff + 1)
    rawStoreU32 (dstPtr + dstOff + 1) nAccs.toUInt32
    copyFwd (dstPtr + dstOff + 5) (msgPtr + srcOff + 2) nAccs.toUInt64 0
    let srcAfterAccs := srcOff + 2 + nAccs.toUInt64
    let dstAfterAccs := dstOff + 5 + nAccs.toUInt64
    let dLen ← rawLoadU16 (msgPtr + srcAfterAccs)
    rawStoreU32 (dstPtr + dstAfterAccs) dLen.toUInt32
    copyFwd (dstPtr + dstAfterAccs + 4) (msgPtr + srcAfterAccs + 2) dLen.toUInt64 0
    writeIxsLoop dstPtr (dstAfterAccs + 4 + dLen.toUInt64) msgPtr (srcAfterAccs + 2 + dLen.toUInt64) (rem - 1)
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

private def writeLookupsLoop (dstPtr : Ptr) (dstOff : UInt64) (msgPtr : Ptr) (srcOff rem : UInt64) : SolanaM Unit := do
  if h : rem == 0 then
    return ()
  else
    pubkeyCopy (dstPtr + dstOff) (msgPtr + srcOff)
    let nW ← rawLoadU8 (msgPtr + srcOff + 32)
    rawStoreU32 (dstPtr + dstOff + 32) nW.toUInt32
    copyFwd (dstPtr + dstOff + 36) (msgPtr + srcOff + 33) nW.toUInt64 0
    let srcAfterW := srcOff + 33 + nW.toUInt64
    let dstAfterW := dstOff + 36 + nW.toUInt64
    let nR ← rawLoadU8 (msgPtr + srcAfterW)
    rawStoreU32 (dstPtr + dstAfterW) nR.toUInt32
    copyFwd (dstPtr + dstAfterW + 4) (msgPtr + srcAfterW + 1) nR.toUInt64 0
    writeLookupsLoop dstPtr (dstAfterW + 4 + nR.toUInt64) msgPtr (srcAfterW + 1 + nR.toUInt64) (rem - 1)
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

@[noinline] def writeVaultTxMsg (dstPtr msgPtr : Ptr) : SolanaM Unit := do
  let b0 ← rawLoadU8 msgPtr
  let b1 ← rawLoadU8 (msgPtr + 1)
  let b2 ← rawLoadU8 (msgPtr + 2)
  rawStoreU8 dstPtr b0
  rawStoreU8 (dstPtr + 1) b1
  rawStoreU8 (dstPtr + 2) b2
  let nKeys ← rawLoadU8 (msgPtr + 3)
  rawStoreU32 (dstPtr + 3) nKeys.toUInt32
  let keysBytes := nKeys.toUInt64 * 32
  copyFwd (dstPtr + 7) (msgPtr + 4) keysBytes 0
  let srcIxs := 4 + keysBytes
  let dstIxs := 7 + keysBytes
  let nIxs ← rawLoadU8 (msgPtr + srcIxs)
  rawStoreU32 (dstPtr + dstIxs) nIxs.toUInt32
  let (dstLookups, srcLookups) ← writeIxsLoop dstPtr (dstIxs + 4) msgPtr (srcIxs + 1) nIxs.toUInt64
  let nLookups ← rawLoadU8 (msgPtr + srcLookups)
  rawStoreU32 (dstPtr + dstLookups) nLookups.toUInt32
  writeLookupsLoop dstPtr (dstLookups + 4) msgPtr (srcLookups + 1) nLookups.toUInt64

/-- `"ephemeral_signer"` (16 bytes LE): `8 + 8`. -/
abbrev tagEphem0 : UInt64 := 0x6172656d65687065
abbrev tagEphem1 : UInt64 := 0x72656e6769735f6c

/-- `AddressLookupTab1e1111111111111111111111111` (4 `UInt64` LE words). -/
abbrev lutProg0 : UInt64 := 0x7a9b3397afa67702
abbrev lutProg1 : UInt64 := 0xf54604c992188dc8
abbrev lutProg2 : UInt64 := 0x532ef66692300200
abbrev lutProg3 : UInt64 := 0x00000082492418c1

@[noinline] private def deriveEphemBumpsLoop
    (txKeyPtr progIdPtr dstPtr buf : Ptr) (idx count : UInt8) : SolanaM Unit := do
  if h : idx < count then
    rawStoreU8 (buf + 24) idx
    let outPtr := buf + 48
    let slices := buf + 80
    let bump ← Seeds.findCanonicalBumpLoop slices 7 (buf + 25) outPtr 255
    rawStoreU8 (dstPtr + idx.toUInt64) bump
    deriveEphemBumpsLoop txKeyPtr progIdPtr dstPtr buf (idx + 1) count
  else
    return ()
termination_by count.toNat - idx.toNat
decreasing_by
  have hlt : idx.toNat < count.toNat := UInt8.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt8).toNat = 1 := rfl
  have hsz : count.toNat < UInt8.size := count.toBitVec.isLt
  have hszVal : UInt8.size = 256 := rfl
  have hadd : (idx + 1).toNat = idx.toNat + 1 := by
    rw [UInt8.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

@[noinline] def deriveEphemBumps (txKeyPtr progIdPtr dstPtr : Ptr) (count : UInt8) : SolanaM Unit := do
  if count == 0 then return ()
  let buf ← stackAlloc 192
  rawStoreU64 buf Seeds.tagMultisig
  rawStoreU64 (buf + 8) tagEphem0
  rawStoreU64 (buf + 16) tagEphem1
  Geppetto.Pda.writePdaMarker (buf + 26)
  let slices := buf + 80
  Geppetto.Pda.writeShaSlice slices 0 buf 8
  Geppetto.Pda.writeShaSlice slices 1 txKeyPtr 32
  Geppetto.Pda.writeShaSlice slices 2 (buf + 8) 16
  Geppetto.Pda.writeShaSlice slices 3 (buf + 24) 1
  Geppetto.Pda.writeShaSlice slices 4 (buf + 25) 1
  Geppetto.Pda.writeShaSlice slices 5 progIdPtr 32
  Geppetto.Pda.writeShaSlice slices 6 (buf + 26) 21
  deriveEphemBumpsLoop txKeyPtr progIdPtr dstPtr buf 0 count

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
  SolanaM.require (ephemSigners ≤ 4) Errors.invalidInstructionArgs
  let (msgLen, off3) ← Borsh.readU32 ixPtr ixLen off2
  SolanaM.require (off3 + msgLen.toUInt64 ≤ ixLen) Err.borshIoError
  let offEnd ← Borsh.skipOptionString ixPtr ixLen (off3 + msgLen.toUInt64)
  SolanaM.require (offEnd == ixLen) Err.borshIoError
  let msgPtr := ixPtr + off3
  let vaultMsgSize ← measureVaultTxMsg msgPtr msgLen.toUInt64

  let curTxIdx ← rawLoadU64 (msPtr + MultisigAcc.offTxIndex)
  let newTxIdx := curTxIdx + 1
  rawStoreU64 (msPtr + MultisigAcc.offTxIndex) newTxIdx

  let txBump ← findTxBump (AccountView.keyPtr txAcc) (AccountView.keyPtr multisig) newTxIdx progId
  let vaultBump ← findVaultBump (AccountView.keyPtr multisig) progId vaultIndex

  -- VaultTransaction layout: 8(disc) + 32(ms) + 32(creator) + 8(idx) + 1(bump) + 1(vIdx) + 1(vBump) + 4(ephemLen) + ephemSigners + vaultMsgSize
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

/-- Collect all `totalAccs` `AccountView`s into `allAccsPtr`, resolving duplicate stubs (`dup != 0xFF`)
    to the canonical `AccountView` at `allAccs[dup]`. -/
@[noinline] def collectAllAccs (cursor : Ptr) (idx count : UInt64) (allAccsPtr : Ptr) : SolanaM Unit := do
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
    (ixAccIdxsPtr : Ptr) (numIxAccs numKeys totalWritableLookups : UInt64)
    (numSigners numWritableSigned numWritableUnsigned : UInt8)
    (msgAccsPtr : Ptr) (numMsgAccs : UInt64)
    (protPropKeyPtr protMsKeyPtr protTxKeyPtr : Ptr)
    (metasPtr infosPtr : Ptr) (i : UInt64) : SolanaM Unit := do
  if h : i < numIxAccs then
    let accIdx ← rawLoadU8 (ixAccIdxsPtr + i)
    SolanaM.require (accIdx.toUInt64 < numMsgAccs) Errors.invalidNumberOfAccounts
    let acc ← rawLoadU64 (msgAccsPtr + accIdx.toUInt64 * 8)
    let isStatic := accIdx.toUInt64 < numKeys
    let isSigner : UInt8 := if isStatic && accIdx < numSigners then 1 else 0
    let isWritable : UInt8 :=
      if isStatic then
        if accIdx < numSigners then
          if accIdx < numWritableSigned then 1 else 0
        else
          let unsignedIdx := accIdx - numSigners
          if unsignedIdx < numWritableUnsigned then 1 else 0
      else
        if accIdx.toUInt64 < numKeys + totalWritableLookups then 1 else 0
    if isWritable == 1 then
      let accKey := AccountView.keyPtr acc
      let eqP ← pubkeyEq accKey protPropKeyPtr
      SolanaM.require (!eqP) Errors.protectedAccount
      let eqM ← pubkeyEq accKey protMsKeyPtr
      SolanaM.require (!eqM) Errors.protectedAccount
      let eqT ← pubkeyEq accKey protTxKeyPtr
      SolanaM.require (!eqT) Errors.protectedAccount
    writeMeta (metasPtr + i * 16) acc isWritable isSigner
    writeAccountInfo (infosPtr + i * 56) acc
    buildCpiAccounts ixAccIdxsPtr numIxAccs numKeys totalWritableLookups numSigners numWritableSigned numWritableUnsigned msgAccsPtr numMsgAccs protPropKeyPtr protMsKeyPtr protTxKeyPtr metasPtr infosPtr (i + 1)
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
@[noinline] def execCompiledIxs
    (txPtr txLen : Ptr) (off rem numKeys totalWritableLookups : UInt64)
    (numSigners numWritableSigned numWritableUnsigned : UInt8)
    (msgAccsPtr : Ptr) (numMsgAccs numSignersArr : UInt64)
    (protPropKeyPtr protMsKeyPtr protTxKeyPtr signersArrPtr cpiBuf : Ptr) : SolanaM Unit := do
  if h : rem == 0 then return ()
  else
    -- MultisigCompiledInstruction: program_id_index(u8), account_indexes(Vec<u8>), data(Vec<u8>)
    let (progAccIdx, off1) ← Borsh.readU8 txPtr txLen off
    SolanaM.require (progAccIdx.toUInt64 < numMsgAccs) Errors.invalidNumberOfAccounts
    let progAcc ← rawLoadU64 (msgAccsPtr + progAccIdx.toUInt64 * 8)
    let progExec ← AccountView.isExecutable progAcc
    SolanaM.require progExec Errors.invalidAccount
    let (numIxAccsU32, off2) ← Borsh.readU32 txPtr txLen off1
    let numIxAccs := numIxAccsU32.toUInt64
    SolanaM.require (numIxAccs ≤ 32) Errors.invalidNumberOfAccounts
    SolanaM.require (off2 + numIxAccs ≤ txLen) Err.borshIoError
    let ixAccIdxsPtr := txPtr + off2
    let off3 := off2 + numIxAccs
    let (dataLenU32, off4) ← Borsh.readU32 txPtr txLen off3
    let dataLen := dataLenU32.toUInt64
    SolanaM.require (off4 + dataLen ≤ txLen) Err.borshIoError
    let dataPtr := txPtr + off4
    let nextOff := off4 + dataLen

    let metasPtr := cpiBuf + 40
    let infosPtr := cpiBuf + 552
    buildCpiAccounts ixAccIdxsPtr numIxAccs numKeys totalWritableLookups numSigners numWritableSigned numWritableUnsigned msgAccsPtr numMsgAccs protPropKeyPtr protMsKeyPtr protTxKeyPtr metasPtr infosPtr 0
    writeInstruction cpiBuf (AccountView.keyPtr progAcc) metasPtr numIxAccs dataPtr dataLen
    let rc ← sysInvokeSignedC cpiBuf infosPtr numIxAccs signersArrPtr numSignersArr
    SolanaM.require (rc == 0) rc

    execCompiledIxs txPtr txLen nextOff (rem - 1) numKeys totalWritableLookups numSigners numWritableSigned numWritableUnsigned msgAccsPtr numMsgAccs numSignersArr protPropKeyPtr protMsKeyPtr protTxKeyPtr signersArrPtr cpiBuf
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

def skipCompiledIxs (txPtr txLen off rem : UInt64) : SolanaM UInt64 := do
  if h : rem == 0 then return off
  else
    let (_, off1) ← Borsh.readU8 txPtr txLen off
    let (nAccs, off2) ← Borsh.readU32 txPtr txLen off1
    let off3 := off2 + nAccs.toUInt64
    SolanaM.require (off3 ≤ txLen) Errors.invalidTransactionMessage
    let (dLen, off4) ← Borsh.readU32 txPtr txLen off3
    let nextOff := off4 + dLen.toUInt64
    SolanaM.require (nextOff ≤ txLen) Errors.invalidTransactionMessage
    skipCompiledIxs txPtr txLen nextOff (rem - 1)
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

private def checkLutProgramOwner (ownerPtr : Ptr) : SolanaM Bool := do
  let w0 ← rawLoadU64 ownerPtr
  let w1 ← rawLoadU64 (ownerPtr + 8)
  let w2 ← rawLoadU64 (ownerPtr + 16)
  let w3 ← rawLoadU64 (ownerPtr + 24)
  return w0 == lutProg0 && w1 == lutProg1 && w2 == lutProg2 && w3 == lutProg3

private def verifyLutIndexesLoop
    (txPtr idxOff count lutPtr lutLen msgAccsPtr cursor : UInt64) : SolanaM UInt64 := do
  if h : count == 0 then return cursor
  else
    let lutIdx ← rawLoadU8 (txPtr + idxOff)
    let addrOff : UInt64 := 56 + lutIdx.toUInt64 * 32
    SolanaM.require (addrOff + 32 ≤ lutLen) Errors.invalidAccount
    let msgAcc ← rawLoadU64 (msgAccsPtr + cursor * 8)
    let eq ← pubkeyEq (lutPtr + addrOff) (AccountView.keyPtr msgAcc)
    SolanaM.require eq Errors.invalidAccount
    verifyLutIndexesLoop txPtr (idxOff + 1) (count - 1) lutPtr lutLen msgAccsPtr (cursor + 1)
termination_by count.toNat
decreasing_by
  have hne : count ≠ 0 := by intro h0; simp [h0] at h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < count.toNat := by
    have hnz : count.toNat ≠ 0 := fun hz => hne (UInt64.toNat_inj.mp (by rw [hz]; rfl))
    omega
  change (count - 1).toNat < count.toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]
  omega

def countLookupsLoop (txPtr txLen off rem wSum rSum : UInt64) : SolanaM (UInt64 × UInt64) := do
  if h : rem == 0 then return (wSum, rSum)
  else
    let o1 := off + 32
    let (nW, o2) ← Borsh.readU32 txPtr txLen o1
    let o3 := o2 + nW.toUInt64
    SolanaM.require (o3 ≤ txLen) Errors.invalidTransactionMessage
    let (nR, o4) ← Borsh.readU32 txPtr txLen o3
    let o5 := o4 + nR.toUInt64
    SolanaM.require (o5 ≤ txLen) Errors.invalidTransactionMessage
    countLookupsLoop txPtr txLen o5 (rem - 1) (wSum + nW.toUInt64) (rSum + nR.toUInt64)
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

def verifyLookupsLoop
    (txPtr txLen off idx numLookups lutAccsPtr msgAccsPtr wCur rCur : UInt64) : SolanaM Unit := do
  if h : idx < numLookups then
    let lutAcc ← rawLoadU64 (lutAccsPtr + idx * 8)
    let ownerOk ← checkLutProgramOwner (AccountView.ownerPtr lutAcc)
    SolanaM.require ownerOk Errors.invalidAccount
    let eqKey ← pubkeyEq (AccountView.keyPtr lutAcc) (txPtr + off)
    SolanaM.require eqKey Errors.invalidAccount
    let lutLen ← AccountView.dataLen lutAcc
    SolanaM.require (lutLen ≥ 56) Errors.invalidAccount
    let lutPtr := AccountView.dataPtr lutAcc
    let (nW, o2) ← Borsh.readU32 txPtr txLen (off + 32)
    let wCur' ← verifyLutIndexesLoop txPtr o2 nW.toUInt64 lutPtr lutLen msgAccsPtr wCur
    let (nR, o4) ← Borsh.readU32 txPtr txLen (o2 + nW.toUInt64)
    let rCur' ← verifyLutIndexesLoop txPtr o4 nR.toUInt64 lutPtr lutLen msgAccsPtr rCur
    verifyLookupsLoop txPtr txLen (o4 + nR.toUInt64) (idx + 1) numLookups lutAccsPtr msgAccsPtr wCur' rCur'
  else
    return ()
termination_by numLookups.toNat - idx.toNat
decreasing_by
  have hlt : idx.toNat < numLookups.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hsz : numLookups.toNat < UInt64.size := numLookups.toBitVec.isLt
  have hszVal : UInt64.size = 18446744073709551616 := rfl
  have hadd : (idx + 1).toNat = idx.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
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

@[noinline] private def findEphemBumpInRemLoop
    (msgAccsPtr numMsgAccs : UInt64) (buf : Ptr) (b : UInt8) : SolanaM UInt8 := do
  rawStoreU8 (buf + 25) b
  let outPtr := buf + 48
  let slices := buf + 80
  let rc ← sha256 slices 7 outPtr
  if rc == 0 then
    let matched ← matchAnyRemAcc outPtr msgAccsPtr 0 numMsgAccs
    if matched then return b
  if h : b == 0 then SolanaM.fail Err.invalidSeeds
  else findEphemBumpInRemLoop msgAccsPtr numMsgAccs buf (b - 1)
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

@[noinline] private def findEphemBumpForRem
    (txKeyPtr progIdPtr msgAccsPtr : Ptr) (numMsgAccs : UInt64) (ephemIdx startBump : UInt8) : SolanaM UInt8 := do
  let ebuf ← stackAlloc 192
  rawStoreU64 ebuf Seeds.tagMultisig
  rawStoreU64 (ebuf + 8) tagEphem0
  rawStoreU64 (ebuf + 16) tagEphem1
  rawStoreU8  (ebuf + 24) ephemIdx
  Geppetto.Pda.writePdaMarker (ebuf + 26)
  let slices := ebuf + 80
  Geppetto.Pda.writeShaSlice slices 0 ebuf 8
  Geppetto.Pda.writeShaSlice slices 1 txKeyPtr 32
  Geppetto.Pda.writeShaSlice slices 2 (ebuf + 8) 16
  Geppetto.Pda.writeShaSlice slices 3 (ebuf + 24) 1
  Geppetto.Pda.writeShaSlice slices 4 (ebuf + 25) 1
  Geppetto.Pda.writeShaSlice slices 5 progIdPtr 32
  Geppetto.Pda.writeShaSlice slices 6 (ebuf + 26) 21
  findEphemBumpInRemLoop msgAccsPtr numMsgAccs ebuf startBump

private def matchesAnyPdaKey (keyPtr pdaKeysPtr : Ptr) (i n : UInt64) : SolanaM Bool := do
  if h : i < n then
    let eq ← pubkeyEq keyPtr (pdaKeysPtr + i * 32)
    if eq then return true
    matchesAnyPdaKey keyPtr pdaKeysPtr (i + 1) n
  else
    return false
termination_by n.toNat - i.toNat
decreasing_by
  have hlt : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hsz : n.toNat < UInt64.size := n.toBitVec.isLt
  have hszVal : UInt64.size = 18446744073709551616 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Validate all resolved message accounts against the stored static keys, requested writability,
    and outer signer status (exempting only the derived Vault PDA and Ephemeral Signer PDAs). -/
@[noinline] def validateMsgAccounts
    (staticKeysPtr msgAccsPtr pdaKeysPtr : Ptr)
    (numKeys totalWritableLookups numMsgAccs numPdaSigners : UInt64)
    (numSigners numWritableSigned numWritableUnsigned : UInt8)
    (i : UInt64) : SolanaM Unit := do
  if h : i < numMsgAccs then
    let acc ← rawLoadU64 (msgAccsPtr + i * 8)
    let isStatic := i < numKeys
    if isStatic then
      let eq ← pubkeyEq (AccountView.keyPtr acc) (staticKeysPtr + i * 32)
      SolanaM.require eq Errors.invalidAccount
    let isWritable :=
      if isStatic then
        if i < numSigners.toUInt64 then
          i < numWritableSigned.toUInt64
        else
          (i - numSigners.toUInt64) < numWritableUnsigned.toUInt64
      else
        i < numKeys + totalWritableLookups
    if isWritable then
      AccountView.requireWritable acc
    if isStatic && i < numSigners.toUInt64 then
      let outerSig ← AccountView.isSigner acc
      if !outerSig then
        let pdaSig ← matchesAnyPdaKey (AccountView.keyPtr acc) pdaKeysPtr 0 numPdaSigners
        SolanaM.require pdaSig Errors.invalidAccount
    validateMsgAccounts staticKeysPtr msgAccsPtr pdaKeysPtr numKeys totalWritableLookups numMsgAccs numPdaSigners numSigners numWritableSigned numWritableUnsigned (i + 1)
  else
    return ()
termination_by numMsgAccs.toNat - i.toNat
decreasing_by
  have hlt : i.toNat < numMsgAccs.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hsz : numMsgAccs.toNat < UInt64.size := numMsgAccs.toBitVec.isLt
  have hszVal : UInt64.size = 18446744073709551616 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Derive exact Vault PDA address into `outKeyPtr` using `storedBump`. -/
@[noinline] def deriveVaultKeyWithBump
    (multisigKeyPtr progIdPtr outKeyPtr : Ptr) (vaultIndex storedBump : UInt8) : SolanaM Unit := do
  let vbuf ← stackAlloc 152
  rawStoreU64 vbuf Seeds.tagMultisig
  rawStoreU32 (vbuf + 8) Seeds.tagVault0
  rawStoreU8  (vbuf + 12) Seeds.tagVault1
  rawStoreU8  (vbuf + 13) vaultIndex
  rawStoreU8  (vbuf + 14) storedBump
  Geppetto.Pda.writePdaMarker (vbuf + 15)
  let vslices := vbuf + 40
  Geppetto.Pda.writeShaSlice vslices 0 vbuf 8
  Geppetto.Pda.writeShaSlice vslices 1 multisigKeyPtr 32
  Geppetto.Pda.writeShaSlice vslices 2 (vbuf + 8) 5
  Geppetto.Pda.writeShaSlice vslices 3 (vbuf + 13) 1
  Geppetto.Pda.writeShaSlice vslices 4 (vbuf + 14) 1
  Geppetto.Pda.writeShaSlice vslices 5 progIdPtr 32
  Geppetto.Pda.writeShaSlice vslices 6 (vbuf + 15) 21
  let rc ← sha256 vslices 7 outKeyPtr
  SolanaM.require (rc == 0) Errors.invalidAccount

@[noinline] def writeEphemSignersLoop
    (ephemBumpsPtr txKeyPtr progIdPtr pdaKeysPtr sbuf tagBuf ebuf : Ptr) (idx count : UInt64) : SolanaM Unit := do
  if h : idx < count then
    let bump ← rawLoadU8 (ephemBumpsPtr + idx)
    rawStoreU64 ebuf Seeds.tagMultisig
    rawStoreU64 (ebuf + 8) tagEphem0
    rawStoreU64 (ebuf + 16) tagEphem1
    rawStoreU8  (ebuf + 24) idx.toUInt8
    rawStoreU8  (ebuf + 25) bump
    Geppetto.Pda.writePdaMarker (ebuf + 26)
    let slices := ebuf + 48
    Geppetto.Pda.writeShaSlice slices 0 ebuf 8
    Geppetto.Pda.writeShaSlice slices 1 txKeyPtr 32
    Geppetto.Pda.writeShaSlice slices 2 (ebuf + 8) 16
    Geppetto.Pda.writeShaSlice slices 3 (ebuf + 24) 1
    Geppetto.Pda.writeShaSlice slices 4 (ebuf + 25) 1
    Geppetto.Pda.writeShaSlice slices 5 progIdPtr 32
    Geppetto.Pda.writeShaSlice slices 6 (ebuf + 26) 21
    let rc ← sha256 slices 7 (pdaKeysPtr + (1 + idx) * 32)
    SolanaM.require (rc == 0) Errors.invalidAccount

    let t := tagBuf + 16 + idx * 2
    rawStoreU8 t idx.toUInt8
    rawStoreU8 (t + 1) bump
    let s := sbuf + (1 + idx) * 80
    rawStoreU64 s tagBuf
    rawStoreU64 (s + 8) 8
    rawStoreU64 (s + 16) txKeyPtr
    rawStoreU64 (s + 24) 32
    rawStoreU64 (s + 32) (tagBuf + 24)
    rawStoreU64 (s + 40) 16
    rawStoreU64 (s + 48) t
    rawStoreU64 (s + 56) 1
    rawStoreU64 (s + 64) (t + 1)
    rawStoreU64 (s + 72) 1
    let arrEntry := sbuf + 400 + (1 + idx) * 16
    rawStoreU64 arrEntry s
    rawStoreU64 (arrEntry + 8) 5
    writeEphemSignersLoop ephemBumpsPtr txKeyPtr progIdPtr pdaKeysPtr sbuf tagBuf ebuf (idx + 1) count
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

@[noinline] def vaultTransactionExecute (input a0 : AccountView) (progId : Ptr) : SolanaM Unit := do
  let allAccsPtr ← stackAlloc 288
  let sbuf ← stackAlloc 480
  let tagBuf ← stackAlloc 48
  let cpiBuf ← stackAlloc 2368
  let pdaKeysPtr := cpiBuf
  let ebuf := cpiBuf + 160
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
  let txBump ← rawLoadU8 (txPtr + VaultTxAcc.offBump)
  Seeds.verifyTransactionPda (AccountView.keyPtr txAcc) (AccountView.keyPtr multisig) progId txIdx txBump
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
  SolanaM.require (i64Ge now approvedTs && now - approvedTs ≥ timeLock.toUInt64) Errors.timeLockNotReleased

  -- Parse `VaultTransactionMessage` starting after `ephemeral_signer_bumps`
  let ephemLen ← rawLoadU32 (txPtr + VaultTxAcc.offEphemLen)
  SolanaM.require (ephemLen ≤ 4) Err.invalidAccountData
  let msgOff := VaultTxAcc.offEphemBumps + ephemLen.toUInt64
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

  -- Collect all accounts (resolving any duplicate stubs) and split remaining_accounts = [LUTs.., msgAccs..]
  let numRem := totalAccs - 4
  SolanaM.require (totalAccs ≤ 36) Errors.invalidNumberOfAccounts
  SolanaM.require (numRem == numLookups + numKeys + totalWritableLookups + totalReadonlyLookups) Errors.invalidNumberOfAccounts
  collectAllAccs a0 0 totalAccs allAccsPtr
  let lutAccsPtr := allAccsPtr + 32
  let msgAccsPtr := lutAccsPtr + numLookups * 8
  let numMsgAccs := numRem - numLookups
  if numLookups > 0 then
    verifyLookupsLoop txPtr txLen lookupsOff 0 numLookups lutAccsPtr msgAccsPtr numKeys (numKeys + totalWritableLookups)

  -- Build Vault PDA signer seeds + Ephemeral Signer PDA seeds in `sbuf` (`[0..400]` seeds, `[400..480]` array)
  let vaultIndex ← rawLoadU8 (txPtr + VaultTxAcc.offVaultIndex)
  let vaultBump ← rawLoadU8 (txPtr + VaultTxAcc.offVaultBump)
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
    writeEphemSignersLoop (txPtr + VaultTxAcc.offEphemBumps) (AccountView.keyPtr txAcc) progId pdaKeysPtr sbuf tagBuf ebuf 0 ephemLen.toUInt64

  -- C1: Bind all resolved static accounts, writability, and signer privileges before CPI
  validateMsgAccounts (txPtr + off4) msgAccsPtr pdaKeysPtr numKeys totalWritableLookups numMsgAccs (1 + ephemLen.toUInt64) numSigners numWritableSigned numWritableUnsigned 0

  -- Mark proposal Executed before CPI (prevents self-CPI reentrancy)
  rawStoreU8 (propPtr + ProposalAcc.offStatus) ProposalAcc.statusExecuted
  rawStoreU64 (propPtr + ProposalAcc.offTs) now

  -- Execute all compiled instructions using hoisted stack CPI buffer (40B ix + 32*16B metas + 32*56B infos)
  execCompiledIxs txPtr txLen off6 numIxsU32.toUInt64 numKeys totalWritableLookups numSigners numWritableSigned numWritableUnsigned msgAccsPtr numMsgAccs (1 + ephemLen.toUInt64) (AccountView.keyPtr proposal) (AccountView.keyPtr multisig) (AccountView.keyPtr txAcc) signersArrPtr cpiBuf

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
  let txBump ← rawLoadU8 (txPtr + VaultTxAcc.offBump)
  Seeds.verifyTransactionPda (AccountView.keyPtr txAcc) (AccountView.keyPtr multisig) progId txIdx txBump
  let staleIdx ← rawLoadU64 (msPtr + MultisigAcc.offStaleTxIndex)
  let isStale := txIdx ≤ staleIdx

  let _ ← Seeds.findCanonicalProposalBump (AccountView.keyPtr proposal) (AccountView.keyPtr multisig) progId txIdx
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

end LeanMultisig.Geppetto.VaultIx
