/-
  LeanMultisig.Effects.VaultExec
  Shared, capability-gated vault & batch transaction execution and CPI boundary.

  Security boundary:
  - `ValidatedVaultExecution.mk` is `private` to this module.
  - `buildCpiAccounts`, `execCompiledIxs`, and vault/ephemeral PDA signer-seed
    construction are `private` to this module.
  - Both `Program` (`VaultIx`, `BatchIx`) and `Geppetto` (`VaultIx`) route through
    `executeApprovedMessage`, which validates all lookup tables, binds every
    resolved static account key, writability, and signer privilege to the stored
    message, marks execution state (CEI) before CPI, and only then invokes
    `sysInvokeSignedC`.
-/
import LeanSVM
import LeanSVM.Verify
import LeanMultisig.Wire.Discriminators
import LeanMultisig.Wire.Errors
import LeanMultisig.Wire.Seeds
import LeanMultisig.Wire.Borsh
import LeanMultisig.Program.Accounts
import LeanMultisig.Program.Helpers

namespace LeanMultisig.Effects.VaultExec

open LeanSVM
open LeanSVM.CPI
open LeanMultisig.Wire
open LeanMultisig.Program.Accounts
open LeanMultisig.Program.Helpers

/-- `"ephemeral_signer"` (16 bytes LE): `8 + 8`. -/
abbrev tagEphem0 : UInt64 := 0x6172656d65687065
abbrev tagEphem1 : UInt64 := 0x72656e6769735f6c

/-- `AddressLookupTab1e1111111111111111111111111` (4 `UInt64` LE words). -/
abbrev lutProg0 : UInt64 := 0x7a9b3397afa67702
abbrev lutProg1 : UInt64 := 0xf54604c992188dc8
abbrev lutProg2 : UInt64 := 0x532ef66692300200
abbrev lutProg3 : UInt64 := 0x00000082492418c1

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

@[noinline] def skipCompiledIxs (txPtr txLen off rem : UInt64) : SolanaM UInt64 := do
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

@[noinline] def countLookupsLoop (txPtr txLen off rem wSum rSum : UInt64) : SolanaM (UInt64 × UInt64) := do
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

@[noinline] def verifyLookupsLoop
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

def matchesAnyPdaKey (keyPtr pdaKeysPtr : Ptr) (i n : UInt64) : SolanaM Bool := do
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

/-- Derive exact Vault PDA address into `outKeyPtr` using `storedBump` and caller-provided `vbuf` (`≥ 152` bytes). -/
@[noinline] def deriveVaultKeyWithBump
    (multisigKeyPtr progIdPtr outKeyPtr vbuf : Ptr) (vaultIndex storedBump : UInt8) : SolanaM Unit := do
  rawStoreU64 vbuf Seeds.tagMultisig
  rawStoreU32 (vbuf + 8) Seeds.tagVault0
  rawStoreU8  (vbuf + 12) Seeds.tagVault1
  rawStoreU8  (vbuf + 13) vaultIndex
  rawStoreU8  (vbuf + 14) storedBump
  let vslices := vbuf + 40
  Seeds.writeShaSlice vslices 0 vbuf 8
  Seeds.writeShaSlice vslices 1 multisigKeyPtr 32
  Seeds.writeShaSlice vslices 2 (vbuf + 8) 5
  Seeds.writeShaSlice vslices 3 (vbuf + 13) 1
  Seeds.writeShaSlice vslices 4 (vbuf + 14) 1
  let rc ← createProgramAddress vslices 5 progIdPtr outKeyPtr
  SolanaM.require (rc == 0) Err.invalidSeeds

@[noinline] private def writeEphemSignersLoop
    (ephemBumpsPtr txKeyPtr progIdPtr pdaKeysPtr sbuf tagBuf ebuf : Ptr) (idx count : UInt64) : SolanaM Unit := do
  if h : idx < count then
    let bump ← rawLoadU8 (ephemBumpsPtr + idx)
    rawStoreU64 ebuf Seeds.tagMultisig
    rawStoreU64 (ebuf + 8) tagEphem0
    rawStoreU64 (ebuf + 16) tagEphem1
    rawStoreU8  (ebuf + 24) idx.toUInt8
    rawStoreU8  (ebuf + 25) bump
    let slices := ebuf + 48
    Seeds.writeShaSlice slices 0 ebuf 8
    Seeds.writeShaSlice slices 1 txKeyPtr 32
    Seeds.writeShaSlice slices 2 (ebuf + 8) 16
    Seeds.writeShaSlice slices 3 (ebuf + 24) 1
    Seeds.writeShaSlice slices 4 (ebuf + 25) 1
    let rc ← createProgramAddress slices 5 progIdPtr (pdaKeysPtr + (1 + idx) * 32)
    SolanaM.require (rc == 0) Err.invalidSeeds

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

/-- Build `SolAccountMeta` (`16` bytes each) and `SolAccountInfo` (`56` bytes each) for a compiled instruction. -/
@[noinline] private def buildCpiAccounts
    (ixAccIdxsPtr : Ptr) (numIxAccs numKeys totalWritableLookups : UInt64)
    (numSigners numWritableSigned numWritableUnsigned : UInt8)
    (msgAccsPtr : Ptr) (numMsgAccs : UInt64)
    (protPropKeyPtr protMsKeyPtr protTxKeyPtr protExtraKeyPtr : Ptr)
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
      if protExtraKeyPtr != 0 then
        let eqE ← pubkeyEq accKey protExtraKeyPtr
        SolanaM.require (!eqE) Errors.protectedAccount
    writeMeta (metasPtr + i * 16) acc isWritable isSigner
    writeAccountInfo (infosPtr + i * 56) acc
    buildCpiAccounts ixAccIdxsPtr numIxAccs numKeys totalWritableLookups numSigners numWritableSigned numWritableUnsigned msgAccsPtr numMsgAccs protPropKeyPtr protMsKeyPtr protTxKeyPtr protExtraKeyPtr metasPtr infosPtr (i + 1)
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

/-- Execute all compiled instructions in `VaultTransactionMessage` sequentially using caller-allocated `cpiBuf`.
    Private to `VaultExec`: can only be reached through `executeApprovedMessage` after `ValidatedVaultExecution`
    is constructed. -/
@[noinline] private def execCompiledIxs
    (txPtr txLen : Ptr) (off rem numKeys totalWritableLookups : UInt64)
    (numSigners numWritableSigned numWritableUnsigned : UInt8)
    (msgAccsPtr : Ptr) (numMsgAccs numSignersArr : UInt64)
    (protPropKeyPtr protMsKeyPtr protTxKeyPtr protExtraKeyPtr signersArrPtr cpiBuf : Ptr) : SolanaM Unit := do
  if h : rem == 0 then return ()
  else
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
    buildCpiAccounts ixAccIdxsPtr numIxAccs numKeys totalWritableLookups numSigners numWritableSigned numWritableUnsigned msgAccsPtr numMsgAccs protPropKeyPtr protMsKeyPtr protTxKeyPtr protExtraKeyPtr metasPtr infosPtr 0
    writeInstruction cpiBuf (AccountView.keyPtr progAcc) metasPtr numIxAccs dataPtr dataLen
    let rc ← sysInvokeSignedC cpiBuf infosPtr numIxAccs signersArrPtr numSignersArr
    SolanaM.require (rc == 0) rc

    execCompiledIxs txPtr txLen nextOff (rem - 1) numKeys totalWritableLookups numSigners numWritableSigned numWritableUnsigned msgAccsPtr numMsgAccs numSignersArr protPropKeyPtr protMsKeyPtr protTxKeyPtr protExtraKeyPtr signersArrPtr cpiBuf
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

/-- Capability token proving that a vault or batch transaction message has been
    parsed, its lookup tables resolved, its vault & ephemeral PDA signers derived,
    and every resolved static account key, writability, and signer privilege bound
    to the stored message. Private constructor prevents bypassing validation. -/
structure ValidatedVaultExecution where
  private mk ::

@[inline] private def validateVaultAccounts
    (staticKeysPtr msgAccsPtr pdaKeysPtr : Ptr)
    (numKeys totalWritableLookups numMsgAccs numPdaSigners : UInt64)
    (numSigners numWritableSigned numWritableUnsigned : UInt8) :
    SolanaM ValidatedVaultExecution := do
  validateMsgAccounts staticKeysPtr msgAccsPtr pdaKeysPtr numKeys totalWritableLookups
    numMsgAccs numPdaSigners numSigners numWritableSigned numWritableUnsigned 0
  return ⟨⟩

@[inline] private def applyValidatedVaultExecution
    (_exec : ValidatedVaultExecution)
    (txPtr txLen : Ptr) (ixsOff numIxs numKeys totalWritableLookups : UInt64)
    (numSigners numWritableSigned numWritableUnsigned : UInt8)
    (msgAccsPtr : Ptr) (numMsgAccs numSignersArr : UInt64)
    (protPropKeyPtr protMsKeyPtr protTxKeyPtr protExtraKeyPtr signersArrPtr cpiBuf : Ptr)
    (propPtr : Ptr) (now : UInt64)
    (isBatch : Bool) (batchPtr : Ptr) (nextExecIdx batchSize : UInt32) : SolanaM Unit := do
  -- Checks-Effects-Interactions: mark proposal / batch execution state before CPI (prevents self-CPI reentrancy)
  if isBatch then
    rawStoreU32 (batchPtr + 87) nextExecIdx
    if nextExecIdx == batchSize then
      rawStoreU8 (propPtr + ProposalAcc.offStatus) ProposalAcc.statusExecuted
      rawStoreU64 (propPtr + ProposalAcc.offTs) now
  else
    rawStoreU8 (propPtr + ProposalAcc.offStatus) ProposalAcc.statusExecuted
    rawStoreU64 (propPtr + ProposalAcc.offTs) now

  execCompiledIxs txPtr txLen ixsOff numIxs numKeys totalWritableLookups
    numSigners numWritableSigned numWritableUnsigned msgAccsPtr numMsgAccs
    numSignersArr protPropKeyPtr protMsKeyPtr protTxKeyPtr protExtraKeyPtr
    signersArrPtr cpiBuf

/-- Shared vault & batch execution entry point: validates message accounts & signer bindings,
    atomically updates execution state (CEI), and invokes compiled CPI instructions. -/
@[noinline] def executeApprovedMessage
    (input a0 : AccountView) (progId : Ptr)
    (multisig proposal txAcc : AccountView)
    (ephemSeedKeyPtr protTxKeyPtr protExtraKeyPtr : Ptr)
    (offEphemLen offEphemBumps : UInt64)
    (vaultIndex vaultBump : UInt8)
    (numFixedAccs : UInt64)
    (now : UInt64)
    (isBatch : Bool) (batchPtr : Ptr) (nextExecIdx batchSize : UInt32)
    (allAccsPtr sbuf tagBuf cpiBuf : Ptr) : SolanaM Unit := do
  let pdaKeysPtr := cpiBuf
  let ebuf := cpiBuf + 160
  let totalAccs ← Input.numAccounts input
  let txPtr := AccountView.dataPtr txAcc
  let txLen ← AccountView.dataLen txAcc

  let ephemLen ← rawLoadU32 (txPtr + offEphemLen)
  SolanaM.require (ephemLen ≤ 4) Err.invalidAccountData
  let msgOff := offEphemBumps + ephemLen.toUInt64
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

  let numRem := totalAccs - numFixedAccs
  SolanaM.require (totalAccs ≤ 36) Errors.invalidNumberOfAccounts
  SolanaM.require (numRem == numLookups + numKeys + totalWritableLookups + totalReadonlyLookups) Errors.invalidNumberOfAccounts
  collectAllAccs a0 0 totalAccs allAccsPtr
  let lutAccsPtr := allAccsPtr + numFixedAccs * 8
  let msgAccsPtr := lutAccsPtr + numLookups * 8
  let numMsgAccs := numRem - numLookups
  if numLookups > 0 then
    verifyLookupsLoop txPtr txLen lookupsOff 0 numLookups lutAccsPtr msgAccsPtr numKeys (numKeys + totalWritableLookups)

  deriveVaultKeyWithBump (AccountView.keyPtr multisig) progId pdaKeysPtr sbuf vaultIndex vaultBump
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
    writeEphemSignersLoop (txPtr + offEphemBumps) ephemSeedKeyPtr progId pdaKeysPtr sbuf tagBuf ebuf 0 ephemLen.toUInt64

  let exec ← validateVaultAccounts (txPtr + off4) msgAccsPtr pdaKeysPtr numKeys totalWritableLookups
    numMsgAccs (1 + ephemLen.toUInt64) numSigners numWritableSigned numWritableUnsigned

  applyValidatedVaultExecution exec txPtr txLen off6 numIxsU32.toUInt64 numKeys totalWritableLookups
    numSigners numWritableSigned numWritableUnsigned msgAccsPtr numMsgAccs (1 + ephemLen.toUInt64)
    (AccountView.keyPtr proposal) (AccountView.keyPtr multisig) protTxKeyPtr protExtraKeyPtr
    signersArrPtr cpiBuf (AccountView.dataPtr proposal) now isBatch batchPtr nextExecIdx batchSize

/-! ### Formal Security Specs for `VaultExec` -/

/-- Any successful `verifyLookupsLoop` with `0 < numLookups` validates the first LUT's
    `AddressLookupTab1e` program owner (`lutProg0`), pubkey against `txPtr + off`, and `dataLen ≥ 56`. -/
theorem verifyLookupsLoop_first_lut_bound
    (txPtr txLen off numLookups lutAccsPtr msgAccsPtr wCur rCur : UInt64)
    (s s' : SvmState) (hpos : 0 < numLookups)
    (h : verifyLookupsLoop txPtr txLen off 0 numLookups lutAccsPtr msgAccsPtr wCur rCur s = .ok () s') :
    let lutAcc := s.readU64 lutAccsPtr
    LeanSVM.Verify.readPubkey s (AccountView.keyPtr lutAcc) = LeanSVM.Verify.readPubkey s (txPtr + off) ∧
    s.readU64 (AccountView.ownerPtr lutAcc) = lutProg0 ∧
    56 ≤ s.readU64 (lutAcc + ABI.accDataLenOffset) := by
  unfold verifyLookupsLoop at h
  simp only [hpos, ↓reduceDIte, bind, SolanaM.bind, LeanSVM.rawLoadU64, UInt64.zero_mul,
    UInt64.add_zero] at h
  cases ho : checkLutProgramOwner (AccountView.ownerPtr (s.readU64 lutAccsPtr)) s with
  | err e st => rw [ho] at h; cases h
  | ok ownerOk s1 =>
      have hs1 : s1 = s := by
        unfold checkLutProgramOwner at ho
        dsimp only [bind, SolanaM.bind, pure, SolanaM.pure, LeanSVM.rawLoadU64] at ho
        cases ho; rfl
      rw [hs1] at ho; rw [ho] at h; dsimp only [SolanaM.require] at h
      by_cases hown : ownerOk = true
      · simp only [hown, ↓reduceIte, SolanaM.pure] at h
        cases hk : pubkeyEq (AccountView.keyPtr (s.readU64 lutAccsPtr)) (txPtr + off) s with
        | err e st => rw [hk] at h; cases h
        | ok eqKey s2 =>
            have hs2 := LeanSVM.Verify.PureM.eq_state (LeanSVM.Verify.PureM.pubkeyEq _ _) hk
            rw [hs2] at hk; rw [hk] at h; dsimp only [SolanaM.require] at h
            by_cases heq : eqKey = true
            · simp only [heq, ↓reduceIte, SolanaM.pure, AccountView.dataLen, LeanSVM.rawLoadU64] at h
              by_cases hlen : 56 ≤ s.readU64 (s.readU64 lutAccsPtr + ABI.accDataLenOffset)
              · have hKey : LeanSVM.Verify.readPubkey s (AccountView.keyPtr (s.readU64 lutAccsPtr)) =
                    LeanSVM.Verify.readPubkey s (txPtr + off) := by
                  have hiff := ((LeanSVM.Verify.pubkeyEq_ok_iff _ _ eqKey s s).mp hk).1
                  rw [heq] at hiff
                  exact of_decide_eq_true hiff.symm
                have hLut0 : s.readU64 (AccountView.ownerPtr (s.readU64 lutAccsPtr)) = lutProg0 := by
                  unfold checkLutProgramOwner at ho
                  dsimp only [bind, SolanaM.bind, pure, SolanaM.pure, LeanSVM.rawLoadU64] at ho
                  cases ho
                  simp only [Bool.and_eq_true, beq_iff_eq] at hown
                  exact hown.1.1.1
                exact ⟨hKey, hLut0, hlen⟩
              · simp only [hlen, decide_false, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h; cases h
            · simp only [heq, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h; cases h
      · simp only [hown, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h; cases h

private theorem borsh_readU32_eq_state (buf len off : UInt64) (s : SvmState)
    (p : UInt32 × UInt64) (s' : SvmState)
    (h : (LeanMultisig.Wire.Borsh.readU32 buf len off) s = .ok p s') : s' = s := by
  unfold LeanMultisig.Wire.Borsh.readU32 at h
  dsimp only [bind, SolanaM.bind, pure, SolanaM.pure, SolanaM.require,
    LeanSVM.rawLoadU32] at h
  by_cases hc : (decide (off + 4 ≤ len) && decide (off ≤ off + 4)) = true
  · simp only [hc, ↓reduceIte, SolanaM.pure] at h; cases h; rfl
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h; cases h

/-- `verifyLutIndexesLoop` never mutates `SvmState`. -/
theorem verifyLutIndexesLoop_pure
    (txPtr idxOff count lutPtr lutLen msgAccsPtr cursor : UInt64)
    (s : SvmState) (r : UInt64) (s' : SvmState)
    (h : verifyLutIndexesLoop txPtr idxOff count lutPtr lutLen msgAccsPtr cursor s = .ok r s') :
    s' = s := by
  suffices hgen : ∀ n idxOff count cursor, count.toNat = n →
      verifyLutIndexesLoop txPtr idxOff count lutPtr lutLen msgAccsPtr cursor s = .ok r s' →
      s' = s from hgen _ idxOff count cursor rfl h
  intro n
  induction n with
  | zero =>
      intro idxOff count cursor hdiff h
      unfold verifyLutIndexesLoop at h
      have hc0 : count = 0 := UInt64.toNat_inj.mp hdiff
      subst hc0
      simp only [beq_self_eq_true, ↓reduceDIte, pure, SolanaM.pure] at h
      cases h; rfl
  | succ k ih =>
      intro idxOff count cursor hdiff h
      unfold verifyLutIndexesLoop at h
      have hne : (count == 0) = false := by
        apply Bool.eq_false_iff.mpr
        intro hc
        have : count.toNat = 0 := by rw [beq_iff_eq.mp hc]; rfl
        omega
      simp only [hne, Bool.false_eq_true, ↓reduceDIte, bind, SolanaM.bind,
        LeanSVM.rawLoadU8, LeanSVM.rawLoadU64, SolanaM.require] at h
      by_cases hlen : 56 + (s.readU8 (txPtr + idxOff)).toUInt64 * 32 + 32 ≤ lutLen
      · simp only [hlen, decide_true, ↓reduceIte, SolanaM.pure] at h
        cases hk : pubkeyEq (lutPtr + (56 + (s.readU8 (txPtr + idxOff)).toUInt64 * 32))
            (AccountView.keyPtr (s.readU64 (msgAccsPtr + cursor * 8))) s with
        | err _ _ => rw [hk] at h; cases h
        | ok eq s1 =>
            have hs1 := LeanSVM.Verify.PureM.eq_state (LeanSVM.Verify.PureM.pubkeyEq _ _) hk
            rw [hs1] at hk; rw [hk] at h
            by_cases heq : eq = true
            · simp only [heq, ↓reduceIte, SolanaM.pure] at h
              have h1 : (1 : UInt64).toNat = 1 := rfl
              have hc1 : (count - 1).toNat = k := by
                have hle : (1 : UInt64) ≤ count := UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)
                rw [UInt64.toNat_sub_of_le _ _ hle, h1]; omega
              exact ih (idxOff + 1) (count - 1) (cursor + 1) hc1 h
            · simp only [heq, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h; cases h
      · simp only [hlen, decide_false, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h; cases h

/-- `verifyLookupsLoop` never mutates `SvmState`. -/
theorem verifyLookupsLoop_pure
    (txPtr txLen off idx numLookups lutAccsPtr msgAccsPtr wCur rCur : UInt64)
    (s s' : SvmState)
    (h : verifyLookupsLoop txPtr txLen off idx numLookups lutAccsPtr msgAccsPtr wCur rCur s = .ok () s') :
    s' = s := by
  suffices hgen : ∀ n off idx wCur rCur, numLookups.toNat - idx.toNat = n →
      verifyLookupsLoop txPtr txLen off idx numLookups lutAccsPtr msgAccsPtr wCur rCur s = .ok () s' →
      s' = s from hgen _ off idx wCur rCur rfl h
  intro n
  induction n with
  | zero =>
      intro off idx wCur rCur hdiff h
      unfold verifyLookupsLoop at h
      have hge : ¬ idx < numLookups := by
        intro hlt
        have := UInt64.lt_iff_toNat_lt.mp hlt
        omega
      simp only [hge, ↓reduceDIte, pure, SolanaM.pure] at h
      cases h; rfl
  | succ k ih =>
      intro off idx wCur rCur hdiff h
      unfold verifyLookupsLoop at h
      have hlt : idx < numLookups := UInt64.lt_iff_toNat_lt.mpr (by omega)
      simp only [hlt, ↓reduceDIte, bind, SolanaM.bind, LeanSVM.rawLoadU64] at h
      cases ho : checkLutProgramOwner (AccountView.ownerPtr (s.readU64 (lutAccsPtr + idx * 8))) s with
      | err _ _ => rw [ho] at h; cases h
      | ok ownerOk s1 =>
          have hs1 : s1 = s := by
            unfold checkLutProgramOwner at ho
            dsimp only [bind, SolanaM.bind, pure, SolanaM.pure, LeanSVM.rawLoadU64] at ho
            cases ho; rfl
          rw [hs1] at ho; rw [ho] at h; dsimp only [SolanaM.require] at h
          by_cases hown : ownerOk = true
          · simp only [hown, ↓reduceIte, SolanaM.pure] at h
            cases hk : pubkeyEq (AccountView.keyPtr (s.readU64 (lutAccsPtr + idx * 8))) (txPtr + off) s with
            | err _ _ => rw [hk] at h; cases h
            | ok eqKey s2 =>
                have hs2 := LeanSVM.Verify.PureM.eq_state (LeanSVM.Verify.PureM.pubkeyEq _ _) hk
                rw [hs2] at hk; rw [hk] at h; dsimp only [SolanaM.require] at h
                by_cases heq : eqKey = true
                · simp only [heq, ↓reduceIte, SolanaM.pure, AccountView.dataLen, LeanSVM.rawLoadU64] at h
                  by_cases hlen : 56 ≤ s.readU64 (s.readU64 (lutAccsPtr + idx * 8) + ABI.accDataLenOffset)
                  · simp only [hlen, decide_true, ↓reduceIte, SolanaM.pure] at h
                    cases hr1 : (LeanMultisig.Wire.Borsh.readU32 txPtr txLen (off + 32)) s with
                    | err _ _ => rw [hr1] at h; cases h
                    | ok p1 s3 =>
                        have hs3 := borsh_readU32_eq_state _ _ _ _ _ _ hr1
                        rw [hs3] at hr1; rw [hr1] at h; dsimp only at h
                        cases hw : verifyLutIndexesLoop txPtr p1.2 p1.1.toUInt64
                            (AccountView.dataPtr (s.readU64 (lutAccsPtr + idx * 8)))
                            (s.readU64 (s.readU64 (lutAccsPtr + idx * 8) + ABI.accDataLenOffset))
                            msgAccsPtr wCur s with
                        | err _ _ => rw [hw] at h; cases h
                        | ok wCur' s4 =>
                            have hs4 := verifyLutIndexesLoop_pure _ _ _ _ _ _ _ _ _ _ hw
                            rw [hs4] at hw; rw [hw] at h; dsimp only at h
                            cases hr2 : (LeanMultisig.Wire.Borsh.readU32 txPtr txLen (p1.2 + p1.1.toUInt64)) s with
                            | err _ _ => rw [hr2] at h; cases h
                            | ok p2 s5 =>
                                have hs5 := borsh_readU32_eq_state _ _ _ _ _ _ hr2
                                rw [hs5] at hr2; rw [hr2] at h; dsimp only at h
                                cases hr : verifyLutIndexesLoop txPtr p2.2 p2.1.toUInt64
                                    (AccountView.dataPtr (s.readU64 (lutAccsPtr + idx * 8)))
                                    (s.readU64 (s.readU64 (lutAccsPtr + idx * 8) + ABI.accDataLenOffset))
                                    msgAccsPtr rCur s with
                                | err _ _ => rw [hr] at h; cases h
                                | ok rCur' s6 =>
                                    have hs6 := verifyLutIndexesLoop_pure _ _ _ _ _ _ _ _ _ _ hr
                                    rw [hs6] at hr; rw [hr] at h; dsimp only at h
                                    have h1 : (1 : UInt64).toNat = 1 := rfl
                                    have hsz : numLookups.toNat < UInt64.size := numLookups.toBitVec.isLt
                                    have hszVal : UInt64.size = 18446744073709551616 := rfl
                                    have hltN := UInt64.lt_iff_toNat_lt.mp hlt
                                    have hadd : (idx + 1).toNat = idx.toNat + 1 := by
                                      rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
                                    exact ih (p2.2 + p2.1.toUInt64) (idx + 1) wCur' rCur' (by rw [hadd]; omega) h
                  · simp only [hlen, decide_false, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h; cases h
                · simp only [heq, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h; cases h
          · simp only [hown, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h; cases h

/-- Inductive LUT binding: any successful `verifyLookupsLoop` validates every lookup entry `i`
    with `idx ≤ i < numLookups` (`owner = lutProg0`, `dataLen ≥ 56`, and pubkey matches its
    serialized LUT key in `txPtr`). -/
theorem verifyLookupsLoop_lut_bound_at
    (txPtr txLen off idx numLookups lutAccsPtr msgAccsPtr wCur rCur : UInt64)
    (s s' : SvmState)
    (h : verifyLookupsLoop txPtr txLen off idx numLookups lutAccsPtr msgAccsPtr wCur rCur s = .ok () s') :
    ∀ i : UInt64, idx ≤ i → i < numLookups →
      let lutAcc := s.readU64 (lutAccsPtr + i * 8)
      s.readU64 (AccountView.ownerPtr lutAcc) = lutProg0 ∧
      56 ≤ s.readU64 (lutAcc + ABI.accDataLenOffset) ∧
      ∃ off_i, LeanSVM.Verify.readPubkey s (AccountView.keyPtr lutAcc) = LeanSVM.Verify.readPubkey s (txPtr + off_i) := by
  suffices hgen : ∀ n off idx wCur rCur, numLookups.toNat - idx.toNat = n →
      verifyLookupsLoop txPtr txLen off idx numLookups lutAccsPtr msgAccsPtr wCur rCur s = .ok () s' →
      ∀ i : UInt64, idx ≤ i → i < numLookups →
        let lutAcc := s.readU64 (lutAccsPtr + i * 8)
        s.readU64 (AccountView.ownerPtr lutAcc) = lutProg0 ∧
        56 ≤ s.readU64 (lutAcc + ABI.accDataLenOffset) ∧
        ∃ off_i, LeanSVM.Verify.readPubkey s (AccountView.keyPtr lutAcc) = LeanSVM.Verify.readPubkey s (txPtr + off_i)
    from hgen _ off idx wCur rCur rfl h
  intro n
  induction n with
  | zero =>
      intro off idx wCur rCur hdiff _ i hle hlt
      have := UInt64.le_iff_toNat_le.mp hle
      have := UInt64.lt_iff_toNat_lt.mp hlt
      omega
  | succ k ih =>
      intro off idx wCur rCur hdiff h i hle hlt
      unfold verifyLookupsLoop at h
      have hidx : idx < numLookups := UInt64.lt_iff_toNat_lt.mpr (by omega)
      simp only [hidx, ↓reduceDIte, bind, SolanaM.bind, LeanSVM.rawLoadU64] at h
      cases ho : checkLutProgramOwner (AccountView.ownerPtr (s.readU64 (lutAccsPtr + idx * 8))) s with
      | err _ _ => rw [ho] at h; cases h
      | ok ownerOk s1 =>
          have hs1 : s1 = s := by
            unfold checkLutProgramOwner at ho
            dsimp only [bind, SolanaM.bind, pure, SolanaM.pure, LeanSVM.rawLoadU64] at ho
            cases ho; rfl
          rw [hs1] at ho; rw [ho] at h; dsimp only [SolanaM.require] at h
          by_cases hown : ownerOk = true
          · simp only [hown, ↓reduceIte, SolanaM.pure] at h
            cases hk : pubkeyEq (AccountView.keyPtr (s.readU64 (lutAccsPtr + idx * 8))) (txPtr + off) s with
            | err _ _ => rw [hk] at h; cases h
            | ok eqKey s2 =>
                have hs2 := LeanSVM.Verify.PureM.eq_state (LeanSVM.Verify.PureM.pubkeyEq _ _) hk
                rw [hs2] at hk; rw [hk] at h; dsimp only [SolanaM.require] at h
                by_cases heq : eqKey = true
                · simp only [heq, ↓reduceIte, SolanaM.pure, AccountView.dataLen, LeanSVM.rawLoadU64] at h
                  by_cases hlen : 56 ≤ s.readU64 (s.readU64 (lutAccsPtr + idx * 8) + ABI.accDataLenOffset)
                  · simp only [hlen, decide_true, ↓reduceIte, SolanaM.pure] at h
                    cases hr1 : (LeanMultisig.Wire.Borsh.readU32 txPtr txLen (off + 32)) s with
                    | err _ _ => rw [hr1] at h; cases h
                    | ok p1 s3 =>
                        have hs3 := borsh_readU32_eq_state _ _ _ _ _ _ hr1
                        rw [hs3] at hr1; rw [hr1] at h; dsimp only at h
                        cases hw : verifyLutIndexesLoop txPtr p1.2 p1.1.toUInt64
                            (AccountView.dataPtr (s.readU64 (lutAccsPtr + idx * 8)))
                            (s.readU64 (s.readU64 (lutAccsPtr + idx * 8) + ABI.accDataLenOffset))
                            msgAccsPtr wCur s with
                        | err _ _ => rw [hw] at h; cases h
                        | ok wCur' s4 =>
                            have hs4 := verifyLutIndexesLoop_pure _ _ _ _ _ _ _ _ _ _ hw
                            rw [hs4] at hw; rw [hw] at h; dsimp only at h
                            cases hr2 : (LeanMultisig.Wire.Borsh.readU32 txPtr txLen (p1.2 + p1.1.toUInt64)) s with
                            | err _ _ => rw [hr2] at h; cases h
                            | ok p2 s5 =>
                                have hs5 := borsh_readU32_eq_state _ _ _ _ _ _ hr2
                                rw [hs5] at hr2; rw [hr2] at h; dsimp only at h
                                cases hr : verifyLutIndexesLoop txPtr p2.2 p2.1.toUInt64
                                    (AccountView.dataPtr (s.readU64 (lutAccsPtr + idx * 8)))
                                    (s.readU64 (s.readU64 (lutAccsPtr + idx * 8) + ABI.accDataLenOffset))
                                    msgAccsPtr rCur s with
                                | err _ _ => rw [hr] at h; cases h
                                | ok rCur' s6 =>
                                    have hs6 := verifyLutIndexesLoop_pure _ _ _ _ _ _ _ _ _ _ hr
                                    rw [hs6] at hr; rw [hr] at h; dsimp only at h
                                    by_cases hieq : i = idx
                                    · subst hieq
                                      have hKey : LeanSVM.Verify.readPubkey s (AccountView.keyPtr (s.readU64 (lutAccsPtr + i * 8))) =
                                          LeanSVM.Verify.readPubkey s (txPtr + off) := by
                                        have hiff := ((LeanSVM.Verify.pubkeyEq_ok_iff _ _ eqKey s s).mp hk).1
                                        rw [heq] at hiff
                                        exact of_decide_eq_true hiff.symm
                                      have hLut0 : s.readU64 (AccountView.ownerPtr (s.readU64 (lutAccsPtr + i * 8))) = lutProg0 := by
                                        unfold checkLutProgramOwner at ho
                                        dsimp only [bind, SolanaM.bind, pure, SolanaM.pure, LeanSVM.rawLoadU64] at ho
                                        cases ho
                                        simp only [Bool.and_eq_true, beq_iff_eq] at hown
                                        exact hown.1.1.1
                                      exact ⟨hLut0, hlen, off, hKey⟩
                                    · have h1 : (1 : UInt64).toNat = 1 := rfl
                                      have hsz : numLookups.toNat < UInt64.size := numLookups.toBitVec.isLt
                                      have hszVal : UInt64.size = 18446744073709551616 := rfl
                                      have hltN := UInt64.lt_iff_toNat_lt.mp hidx
                                      have hadd : (idx + 1).toNat = idx.toNat + 1 := by
                                        rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
                                      have hi_ge : idx + 1 ≤ i := by
                                        have hleN := UInt64.le_iff_toNat_le.mp hle
                                        have hneN : i.toNat ≠ idx.toNat := fun he => hieq (UInt64.toNat_inj.mp he)
                                        exact UInt64.le_iff_toNat_le.mpr (by rw [hadd]; omega)
                                      exact ih (p2.2 + p2.1.toUInt64) (idx + 1) wCur' rCur' (by rw [hadd]; omega) h i hi_ge hlt
                  · simp only [hlen, decide_false, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h; cases h
                · simp only [heq, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h; cases h
          · simp only [hown, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h; cases h

/-- Full-range specialization of `verifyLookupsLoop_lut_bound_at` starting from index `0`. -/
theorem verifyLookupsLoop_all_luts_bound
    (txPtr txLen off numLookups lutAccsPtr msgAccsPtr wCur rCur : UInt64)
    (s s' : SvmState)
    (h : verifyLookupsLoop txPtr txLen off 0 numLookups lutAccsPtr msgAccsPtr wCur rCur s = .ok () s') :
    ∀ i : UInt64, i < numLookups →
      let lutAcc := s.readU64 (lutAccsPtr + i * 8)
      s.readU64 (AccountView.ownerPtr lutAcc) = lutProg0 ∧
      56 ≤ s.readU64 (lutAcc + ABI.accDataLenOffset) ∧
      ∃ off_i, LeanSVM.Verify.readPubkey s (AccountView.keyPtr lutAcc) = LeanSVM.Verify.readPubkey s (txPtr + off_i) :=
  fun i hlt => verifyLookupsLoop_lut_bound_at txPtr txLen off 0 numLookups lutAccsPtr msgAccsPtr wCur rCur s s' h i
    (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)) hlt

/-- `buildCpiAccounts` rejects any writable CPI account whose pubkey aliases `proposal`,
    `multisig`, or `txAcc` (and `protExtraKeyPtr` when non-zero). -/
theorem buildCpiAccounts_first_protects_writable
    (ixAccIdxsPtr : Ptr) (numIxAccs numKeys totalWritableLookups : UInt64)
    (numSigners numWritableSigned numWritableUnsigned : UInt8)
    (msgAccsPtr : Ptr) (numMsgAccs : UInt64)
    (protPropKeyPtr protMsKeyPtr protTxKeyPtr protExtraKeyPtr : Ptr)
    (metasPtr infosPtr : Ptr) (s s' : SvmState)
    (hpos : 0 < numIxAccs)
    (h : buildCpiAccounts ixAccIdxsPtr numIxAccs numKeys totalWritableLookups
          numSigners numWritableSigned numWritableUnsigned msgAccsPtr numMsgAccs
          protPropKeyPtr protMsKeyPtr protTxKeyPtr protExtraKeyPtr metasPtr infosPtr 0 s = .ok () s') :
    let accIdx := s.readU8 ixAccIdxsPtr
    accIdx.toUInt64 < numMsgAccs ∧
    let acc := s.readU64 (msgAccsPtr + accIdx.toUInt64 * 8)
    let isStatic := accIdx.toUInt64 < numKeys
    let isWritable : UInt8 :=
      if isStatic then
        if accIdx < numSigners then if accIdx < numWritableSigned then 1 else 0
        else if accIdx - numSigners < numWritableUnsigned then 1 else 0
      else if accIdx.toUInt64 < numKeys + totalWritableLookups then 1 else 0
    (isWritable = 1 →
      LeanSVM.Verify.readPubkey s (AccountView.keyPtr acc) ≠ LeanSVM.Verify.readPubkey s protPropKeyPtr ∧
      LeanSVM.Verify.readPubkey s (AccountView.keyPtr acc) ≠ LeanSVM.Verify.readPubkey s protMsKeyPtr ∧
      LeanSVM.Verify.readPubkey s (AccountView.keyPtr acc) ≠ LeanSVM.Verify.readPubkey s protTxKeyPtr) := by
  unfold buildCpiAccounts at h
  simp only [hpos, ↓reduceDIte, bind, SolanaM.bind, LeanSVM.rawLoadU8, LeanSVM.rawLoadU64,
    UInt64.add_zero, SolanaM.require] at h
  by_cases hidx : (s.readU8 ixAccIdxsPtr).toUInt64 < numMsgAccs
  · simp only [hidx, decide_true, ↓reduceIte, SolanaM.pure] at h
    refine ⟨hidx, fun hwr => ?_⟩
    simp only [hwr, beq_self_eq_true, ↓reduceIte] at h
    dsimp only [SolanaM.bind] at h
    cases hp : pubkeyEq (AccountView.keyPtr (s.readU64 (msgAccsPtr + (s.readU8 ixAccIdxsPtr).toUInt64 * 8)))
        protPropKeyPtr s with
    | err e st => rw [hp] at h; cases h
    | ok eqP s1 =>
        have hs1 := LeanSVM.Verify.PureM.eq_state (LeanSVM.Verify.PureM.pubkeyEq _ _) hp
        rw [hs1] at hp; rw [hp] at h; dsimp only [SolanaM.require] at h
        by_cases hep : (!eqP) = true
        · simp only [hep, ↓reduceIte, SolanaM.pure] at h
          cases hm : pubkeyEq (AccountView.keyPtr (s.readU64 (msgAccsPtr + (s.readU8 ixAccIdxsPtr).toUInt64 * 8)))
              protMsKeyPtr s with
          | err e st => rw [hm] at h; cases h
          | ok eqM s2 =>
              have hs2 := LeanSVM.Verify.PureM.eq_state (LeanSVM.Verify.PureM.pubkeyEq _ _) hm
              rw [hs2] at hm; rw [hm] at h; dsimp only [SolanaM.require] at h
              by_cases hem : (!eqM) = true
              · simp only [hem, ↓reduceIte, SolanaM.pure] at h
                cases ht : pubkeyEq (AccountView.keyPtr (s.readU64 (msgAccsPtr + (s.readU8 ixAccIdxsPtr).toUInt64 * 8)))
                    protTxKeyPtr s with
                | err e st => rw [ht] at h; cases h
                | ok eqT s3 =>
                    have hs3 := LeanSVM.Verify.PureM.eq_state (LeanSVM.Verify.PureM.pubkeyEq _ _) ht
                    rw [hs3] at ht; rw [ht] at h; dsimp only [SolanaM.require] at h
                    by_cases het : (!eqT) = true
                    · have hneP : LeanSVM.Verify.readPubkey s (AccountView.keyPtr (s.readU64 (msgAccsPtr + (s.readU8 ixAccIdxsPtr).toUInt64 * 8))) ≠
                          LeanSVM.Verify.readPubkey s protPropKeyPtr := by
                        have hiff := ((LeanSVM.Verify.pubkeyEq_ok_iff _ _ eqP s s).mp hp).1
                        have hf : eqP = false := by simpa using hep
                        intro heq; simp [heq] at hiff; rw [hiff] at hf; cases hf
                      have hneM : LeanSVM.Verify.readPubkey s (AccountView.keyPtr (s.readU64 (msgAccsPtr + (s.readU8 ixAccIdxsPtr).toUInt64 * 8))) ≠
                          LeanSVM.Verify.readPubkey s protMsKeyPtr := by
                        have hiff := ((LeanSVM.Verify.pubkeyEq_ok_iff _ _ eqM s s).mp hm).1
                        have hf : eqM = false := by simpa using hem
                        intro heq; simp [heq] at hiff; rw [hiff] at hf; cases hf
                      have hneT : LeanSVM.Verify.readPubkey s (AccountView.keyPtr (s.readU64 (msgAccsPtr + (s.readU8 ixAccIdxsPtr).toUInt64 * 8))) ≠
                          LeanSVM.Verify.readPubkey s protTxKeyPtr := by
                        have hiff := ((LeanSVM.Verify.pubkeyEq_ok_iff _ _ eqT s s).mp ht).1
                        have hf : eqT = false := by simpa using het
                        intro heq; simp [heq] at hiff; rw [hiff] at hf; cases hf
                      exact ⟨hneP, hneM, hneT⟩
                    · simp only [het, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h; cases h
              · simp only [hem, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h; cases h
        · simp only [hep, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h; cases h
  · simp only [hidx, decide_false, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h; cases h

end LeanMultisig.Effects.VaultExec
