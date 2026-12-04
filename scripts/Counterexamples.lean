/-
  scripts/Counterexamples.lean
  Executable `SvmState` counterexamples / regression witnesses proving that the stated
  security properties are falsifiable and reject the exact bug classes:
  1. Vault execution static account substitution (rejected by `validateMsgAccounts`,
     accepted by an unfixed variant lacking the key-binding check).
  2. Live account reinitialization (rejected by `validateFreshPda`).
  3. Cross-multisig `SpendingLimit` close (rejected by `validateSpendingLimitFor`).
-/
import LeanMultisig

open LeanSVM
open LeanMultisig.Wire
open LeanMultisig.Effects

namespace LeanMultisig.Counterexamples

private def errCodeOf {α : Type} : SvmStep α → Option UInt64
  | .ok _ _  => none
  | .err c _ => some c

/-- Base pointers in mock SVM memory. -/
private abbrev staticKeysPtr : Ptr := 0x400001000
private abbrev msgAccsPtr    : Ptr := 0x400002000
private abbrev pdaKeysPtr    : Ptr := 0x400003000
private abbrev acc0Ptr       : Ptr := 0x400004000
private abbrev sysProgPtr    : Ptr := 0x400005000
private abbrev pdaAccPtr     : Ptr := 0x400006000
private abbrev msAccPtr      : Ptr := 0x400007000
private abbrev slAccPtr      : Ptr := 0x400008000
private abbrev progIdPtr     : Ptr := 0x400009000

/-- State where `staticKeys[0] = 0x1111...` while `msgAccs[0].key = 0x2222...` (substituted account). -/
private def substitutedKeyState : SvmState :=
  let s0 := SvmState.empty
  let s1 := s0.writeU64 staticKeysPtr 0x1111111111111111
  let s2 := s1.writeU64 msgAccsPtr acc0Ptr
  let s3 := s2.writeU64 (acc0Ptr + ABI.accKeyOffset) 0x2222222222222222
  s3

/-- Deliberately unfixed `validateMsgAccounts` (omitting `if isStatic` key check),
    modeling the original key-substitution bug. -/
private def validateMsgAccountsUnfixed
    (msgAccsPtr pdaKeysPtr : Ptr)
    (numKeys totalWritableLookups numMsgAccs numPdaSigners : UInt64)
    (numSigners numWritableSigned numWritableUnsigned : UInt8)
    (i : UInt64) : SolanaM Unit := do
  if h : i < numMsgAccs then
    let acc ← rawLoadU64 (msgAccsPtr + i * 8)
    let isStatic := i < numKeys
    let isWritable :=
      if isStatic then
        if i < numSigners.toUInt64 then i < numWritableSigned.toUInt64
        else (i - numSigners.toUInt64) < numWritableUnsigned.toUInt64
      else i < numKeys + totalWritableLookups
    if isWritable then AccountView.requireWritable acc
    if isStatic && i < numSigners.toUInt64 then
      let outerSig ← AccountView.isSigner acc
      if !outerSig then
        let pdaSig ← VaultExec.matchesAnyPdaKey (AccountView.keyPtr acc) pdaKeysPtr 0 numPdaSigners
        SolanaM.require pdaSig Errors.invalidAccount
    validateMsgAccountsUnfixed msgAccsPtr pdaKeysPtr numKeys totalWritableLookups numMsgAccs numPdaSigners
      numSigners numWritableSigned numWritableUnsigned (i + 1)
  else return ()
termination_by numMsgAccs.toNat - i.toNat
decreasing_by
  have hlt : i.toNat < numMsgAccs.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hsz : numMsgAccs.toNat < UInt64.size := numMsgAccs.toBitVec.isLt
  have hszVal : UInt64.size = 18446744073709551616 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Executable witness: production `validateMsgAccounts` rejects the substituted account
    (`some Errors.invalidAccount`), while the unfixed variant accepts it (`none`). -/
theorem counterexample_static_key_substitution :
    errCodeOf (VaultExec.validateMsgAccounts staticKeysPtr msgAccsPtr pdaKeysPtr 1 0 1 0 0 0 0 0 substitutedKeyState) =
      some Errors.invalidAccount ∧
    errCodeOf (validateMsgAccountsUnfixed msgAccsPtr pdaKeysPtr 1 0 1 0 0 0 0 0 substitutedKeyState) =
      none := by
  native_decide

/-- State where `sysProg` is executable System Program, but `pdaAcc` is already initialized (`dataLen = 100`). -/
private def liveAccountState : SvmState :=
  let s0 := SvmState.empty
  let s1 := s0.writeU8 (sysProgPtr + ABI.accIsExecutableOffset) 1
  let s2 := s1.writeU64 (pdaAccPtr + ABI.accDataLenOffset) 100
  s2

theorem counterexample_reinit_live_account :
    errCodeOf (Init.validateFreshPda sysProgPtr pdaAccPtr liveAccountState) =
      some Err.accountAlreadyInitialized := by
  native_decide

/-- State where `slAcc` is owned by `progId` and has `accSpendingLimit` discriminator,
    but belongs to a different multisig (`0xAAAA...` ≠ `0xBBBB...`). -/
private def foreignSpendingLimitState : SvmState :=
  let s0 := SvmState.empty
  let s1 := s0.writeU64 progIdPtr 0x9999999999999999
  let s2 := s1.writeU64 (slAccPtr + ABI.accOwnerOffset) 0x9999999999999999
  let s3 := s2.writeU64 (slAccPtr + ABI.accDataLenOffset) 140
  let s4 := s3.writeU64 (AccountView.dataPtr slAccPtr + SpendingLimit.SpendingAcc.offDisc) Discriminators.accSpendingLimit
  let s5 := s4.writeU64 (AccountView.dataPtr slAccPtr + SpendingLimit.SpendingAcc.offMultisig) 0xAAAAAAAAAAAAAAAA
  let s6 := s5.writeU64 (msAccPtr + ABI.accKeyOffset) 0xBBBBBBBBBBBBBBBB
  s6

theorem counterexample_foreign_spending_limit :
    errCodeOf (SpendingLimit.validateSpendingLimitFor slAccPtr msAccPtr progIdPtr foreignSpendingLimitState) =
      some Errors.invalidAccount := by
  native_decide

end LeanMultisig.Counterexamples

def main : IO Unit := do
  IO.println s!"1. validateMsgAccounts on substitutedKeyState: {repr (LeanMultisig.Counterexamples.errCodeOf (VaultExec.validateMsgAccounts 0x400001000 0x400002000 0x400003000 1 0 1 0 0 0 0 0 (SvmState.empty.writeU64 0x400001000 0x1111111111111111 |>.writeU64 0x400002000 0x400004000 |>.writeU64 (0x400004000 + ABI.accKeyOffset) 0x2222222222222222)))}"
  IO.println "[PASS] All 3 executable counterexamples verified."
