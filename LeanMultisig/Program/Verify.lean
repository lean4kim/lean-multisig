/-
  LeanMultisig.Program.Verify
  Handler-level `SolanaM` verification proofs using `LeanSVM.Verify`:
  - `PureM` state-preservation proofs for Borsh readers and helper predicates
  - Exact value & bounds specifications for `Borsh.readU8` / `readU16` / `readU32` / `readU64`
  - Dispatcher bounds soundness for `Core.entrypoint` and `Entrypoint.entrypoint`
  - Account preconditions for `ProposalIx.proposalActivate`
-/
import LeanSVM.Verify
import LeanMultisig.Wire.Borsh
import LeanMultisig.Program.Accounts
import LeanMultisig.Program.Helpers
import LeanMultisig.Program.ProposalIx
import LeanMultisig.Program.CoreEntrypoint
import LeanMultisig.Program.Entrypoint
import LeanMultisig.Effects.Close
import LeanMultisig.Effects.Init
import LeanMultisig.Effects.SpendingLimit
import LeanMultisig.Effects.VaultExec

namespace LeanMultisig.Program.Verify

open LeanSVM
open LeanSVM.Verify
open LeanMultisig.Wire
open LeanMultisig.Program.Accounts
open LeanMultisig.Program.Helpers

/-! ### 1. `PureM` State-Preservation Proofs for Borsh & Helpers -/

theorem borsh_readU8_pure (base len off err : UInt64) :
    PureM (Borsh.readU8 base len off err) := by
  unfold Borsh.readU8
  exact PureM.bind (PureM.require _ _) (fun _ =>
    PureM.bind (PureM.rawLoadU8 _) (fun _ => PureM.pure _))

theorem borsh_readU16_pure (base len off err : UInt64) :
    PureM (Borsh.readU16 base len off err) := by
  unfold Borsh.readU16
  exact PureM.bind (PureM.require _ _) (fun _ =>
    PureM.bind (PureM.rawLoadU16 _) (fun _ => PureM.pure _))

theorem borsh_readU32_pure (base len off err : UInt64) :
    PureM (Borsh.readU32 base len off err) := by
  unfold Borsh.readU32
  exact PureM.bind (PureM.require _ _) (fun _ =>
    PureM.bind (PureM.rawLoadU32 _) (fun _ => PureM.pure _))

theorem borsh_readU64_pure (base len off err : UInt64) :
    PureM (Borsh.readU64 base len off err) := by
  unfold Borsh.readU64
  exact PureM.bind (PureM.require _ _) (fun _ =>
    PureM.bind (PureM.rawLoadU64 _) (fun _ => PureM.pure _))

theorem borsh_readPubkeyPtr_pure (base len off err : UInt64) :
    PureM (Borsh.readPubkeyPtr base len off err) := by
  unfold Borsh.readPubkeyPtr
  exact PureM.bind (PureM.require _ _) (fun _ => PureM.pure _)

theorem borsh_readOptionPubkey_pure (base len off err : UInt64) :
    PureM (Borsh.readOptionPubkey base len off err) := by
  unfold Borsh.readOptionPubkey
  refine PureM.bind (borsh_readU8_pure _ _ _ _) (fun ⟨tag, off1⟩ => ?_)
  refine PureM.ite (tag == 0) (fun _ => PureM.pure _) (fun _ => ?_)
  refine PureM.bind (PureM.require _ _) (fun _ => ?_)
  exact PureM.bind (borsh_readPubkeyPtr_pure _ _ _ _) (fun _ => PureM.pure _)

theorem isZero32_pure (p : Ptr) : PureM (Helpers.isZero32 p) := by
  unfold Helpers.isZero32
  exact PureM.bind (PureM.rawLoadU64 _) (fun _ =>
    PureM.bind (PureM.rawLoadU64 _) (fun _ =>
      PureM.bind (PureM.rawLoadU64 _) (fun _ =>
        PureM.bind (PureM.rawLoadU64 _) (fun _ => PureM.pure _))))

/-! ### 2. Exact Value & Bounds Specs for Borsh Readers -/

theorem borsh_readU8_spec (base len off err : UInt64) (s s' : SvmState) (v : UInt8) (off' : UInt64)
    (h : Borsh.readU8 base len off err s = .ok (v, off') s') :
    s' = s ∧ off < len ∧ off' = off + 1 ∧ v = s.readU8 (base + off) := by
  unfold Borsh.readU8 at h
  dsimp only [bind, SolanaM.bind] at h
  unfold SolanaM.require at h
  by_cases hlt : off < len
  · simp only [hlt, decide_true, ↓reduceIte] at h
    unfold LeanSVM.rawLoadU8 at h
    cases h
    exact ⟨rfl, hlt, rfl, rfl⟩
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at h
    unfold SolanaM.fail at h
    cases h

theorem borsh_readU32_spec (base len off err : UInt64) (s s' : SvmState) (v : UInt32) (off' : UInt64)
    (h : Borsh.readU32 base len off err s = .ok (v, off') s') :
    s' = s ∧ off + 4 ≤ len ∧ off ≤ off + 4 ∧ off' = off + 4 := by
  unfold Borsh.readU32 at h
  dsimp only [bind, SolanaM.bind] at h
  unfold SolanaM.require at h
  by_cases hcond : (off + 4 ≤ len && off ≤ off + 4) = true
  · simp only [hcond, ↓reduceIte] at h
    unfold LeanSVM.rawLoadU32 at h
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    exact ⟨rfl, hcond.1, hcond.2, rfl⟩
  · simp only [hcond] at h
    unfold SolanaM.fail at h
    cases h

theorem borsh_readU64_spec (base len off err : UInt64) (s s' : SvmState) (v : UInt64) (off' : UInt64)
    (h : Borsh.readU64 base len off err s = .ok (v, off') s') :
    s' = s ∧ off + 8 ≤ len ∧ off ≤ off + 8 ∧ off' = off + 8 ∧ v = s.readU64 (base + off) := by
  unfold Borsh.readU64 at h
  dsimp only [bind, SolanaM.bind] at h
  unfold SolanaM.require at h
  by_cases hcond : (off + 8 ≤ len && off ≤ off + 8) = true
  · simp only [hcond, ↓reduceIte] at h
    unfold LeanSVM.rawLoadU64 at h
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    exact ⟨rfl, hcond.1, hcond.2, rfl, rfl⟩
  · simp only [hcond] at h
    unfold SolanaM.fail at h
    cases h

/-! ### 3. Entrypoint Dispatcher Soundness -/

theorem core_entrypoint_requires_8_bytes (input : Ptr) (s s' : SvmState)
    (h : LeanMultisig.Program.Core.entrypoint input s = .ok () s') :
    ∃ numAccs a0 ix progId s1,
      Input.parseIxOnly input s = .ok (numAccs, a0, ix, progId) s1 ∧ 8 ≤ ix.len := by
  unfold LeanMultisig.Program.Core.entrypoint at h
  dsimp only [bind, SolanaM.bind] at h
  cases hp : Input.parseIxOnly input s with
  | err e st => rw [hp] at h; cases h
  | ok res s1 =>
      rcases res with ⟨numAccs, a0, ix, progId⟩
      have hp' := hp
      rw [hp'] at h
      by_cases hlen : 8 ≤ ix.len
      · exact ⟨numAccs, a0, ix, progId, s1, rfl, hlen⟩
      · unfold SolanaM.require SolanaM.fail at h
        simp [hlen] at h

theorem full_entrypoint_requires_8_bytes (input : Ptr) (s s' : SvmState)
    (h : LeanMultisig.Program.entrypoint input s = .ok () s') :
    ∃ numAccs a0 ix progId s1,
      Input.parseIxOnly input s = .ok (numAccs, a0, ix, progId) s1 ∧ 8 ≤ ix.len := by
  unfold LeanMultisig.Program.entrypoint LeanMultisig.Program.entrypointWithInit at h
  dsimp only [bind, SolanaM.bind] at h
  cases hp : Input.parseIxOnly input s with
  | err e st => rw [hp] at h; cases h
  | ok res s1 =>
      rcases res with ⟨numAccs, a0, ix, progId⟩
      have hp' := hp
      rw [hp'] at h
      by_cases hlen : 8 ≤ ix.len
      · exact ⟨numAccs, a0, ix, progId, s1, rfl, hlen⟩
      · unfold SolanaM.require SolanaM.fail at h
        simp [hlen] at h

/-! ### 4. Handler Account Preconditions (`AccountView` checks) -/

theorem proposalActivate_requires_accounts
    (a0 : AccountView) (progId : Ptr) (s s' : SvmState)
    (h : ProposalIx.proposalActivate a0 progId s = .ok () s') :
    s.readU8 a0 = ABI.nonDupMarker ∧
    ∃ member proposal,
      AccountView.nextCursor a0 s = .ok member s ∧
      s.readU8 (member + ABI.accIsSignerOffset) ≠ 0 ∧
      AccountView.nextCursor member s = .ok proposal s ∧
      s.readU8 proposal = ABI.nonDupMarker ∧
      s.readU8 (proposal + ABI.accIsWritableOffset) ≠ 0 := by
  unfold ProposalIx.proposalActivate at h
  dsimp only [bind, SolanaM.bind] at h
  cases h1 : AccountView.nextCursor a0 s with
  | err e st => rw [h1] at h; cases h
  | ok member s1 =>
      have hs1 : s1 = s := PureM.eq_state (PureM.nextCursor a0) h1
      rw [hs1] at h1
      rw [h1] at h
      dsimp only at h
      cases h2 : AccountView.nextCursor member s with
      | err e st => rw [h2] at h; cases h
      | ok proposal s2 =>
          have hs2 : s2 = s := PureM.eq_state (PureM.nextCursor member) h2
          rw [hs2] at h2
          rw [h2] at h
          dsimp only at h
          simp only [AccountView.requireNonDup, AccountView.requireSigner, AccountView.requireWritable,
            LeanSVM.rawLoadU8, AccountView.isSigner, AccountView.isWritable, SolanaM.require,
            SolanaM.pure, bind, SolanaM.bind, pure] at h
          split at h
          · rename_i _ _ _ ha0
            split at h
            · rename_i _ _ _ hsig
              split at h
              · rename_i _ _ _ hprop
                split at h
                · rename_i _ _ _ hwr
                  split at ha0
                  · rename_i ha0c
                    cases ha0
                    split at hsig
                    · rename_i hsigc
                      cases hsig
                      split at hprop
                      · rename_i hpropc
                        cases hprop
                        split at hwr
                        · rename_i hwrc
                          cases hwr
                          exact ⟨beq_iff_eq.mp ha0c, member, proposal, hs1 ▸ rfl, by simpa using hsigc, h2, beq_iff_eq.mp hpropc, by simpa using hwrc⟩
                        · unfold SolanaM.fail at hwr; cases hwr
                      · unfold SolanaM.fail at hprop; cases hprop
                    · unfold SolanaM.fail at hsig; cases hsig
                  · unfold SolanaM.fail at ha0; cases ha0
                · cases h
              · cases h
            · cases h
          · cases h

/-! ### 5. Strict Borsh `readBool` & `skipOptionString` Verification -/

theorem borsh_readBool_pure (base len off err : UInt64) :
    PureM (Borsh.readBool base len off err) := by
  unfold Borsh.readBool
  refine PureM.bind (borsh_readU8_pure _ _ _ _) (fun ⟨b, _⟩ => ?_)
  exact PureM.bind (PureM.require _ _) (fun _ => PureM.pure _)

theorem borsh_readBool_spec (base len off err : UInt64) (s s' : SvmState)
    (v : Bool) (off' : UInt64)
    (h : Borsh.readBool base len off err s = .ok (v, off') s') :
    s' = s ∧ off < len ∧ off' = off + 1 ∧
    s.readU8 (base + off) ≤ 1 ∧ (v = true ↔ s.readU8 (base + off) = 1) := by
  unfold Borsh.readBool at h
  dsimp only [bind, SolanaM.bind] at h
  cases hu : Borsh.readU8 base len off err s with
  | err e st => rw [hu] at h; cases h
  | ok res s1 =>
      rcases res with ⟨b, o1⟩
      rcases borsh_readU8_spec base len off err s s1 b o1 hu with ⟨hs1, hlt, ho1, hval⟩
      subst hs1; subst ho1
      rw [hu] at h
      dsimp only [SolanaM.require, SolanaM.pure, bind, SolanaM.bind, pure] at h
      by_cases hle : b ≤ 1
      · simp only [hle, decide_true, ↓reduceIte] at h
        cases h
        refine ⟨rfl, hlt, rfl, hval ▸ hle, ?_⟩
        rw [← hval]
        constructor
        · intro hb; exact beq_iff_eq.mp hb
        · intro hb; exact beq_iff_eq.mpr hb
      · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte] at h
        unfold SolanaM.fail at h
        cases h

theorem borsh_skipOptionString_pure (base len off maxLen err : UInt64) :
    PureM (Borsh.skipOptionString base len off maxLen err) := by
  unfold Borsh.skipOptionString
  refine PureM.bind (borsh_readU8_pure _ _ _ _) (fun ⟨tag, _⟩ => ?_)
  refine PureM.ite (tag == 0) (fun _ => PureM.pure _) (fun _ => ?_)
  refine PureM.bind (PureM.require _ _) (fun _ => ?_)
  refine PureM.bind (borsh_readU32_pure _ _ _ _) (fun ⟨_, _⟩ => ?_)
  refine PureM.bind (PureM.require _ _) (fun _ => ?_)
  exact PureM.bind (PureM.require _ _) (fun _ => PureM.pure _)

theorem borsh_skipOptionString_spec (base len off maxLen err : UInt64)
    (s s' : SvmState) (off' : UInt64)
    (h : Borsh.skipOptionString base len off maxLen err s = .ok off' s') :
    s' = s ∧ off < len ∧ off' ≤ len := by
  have hpure : s' = s := PureM.eq_state (borsh_skipOptionString_pure base len off maxLen err) h
  unfold Borsh.skipOptionString at h
  dsimp only [bind, SolanaM.bind] at h
  cases hu : Borsh.readU8 base len off err s with
  | err e st => rw [hu] at h; cases h
  | ok res s1 =>
      rcases res with ⟨tag, o1⟩
      rcases borsh_readU8_spec base len off err s s1 tag o1 hu with ⟨hs1, hlt, ho1, _⟩
      subst hs1; subst ho1
      rw [hu] at h
      dsimp only at h
      by_cases h0 : (tag == 0) = true
      · simp only [h0, ↓reduceIte, SolanaM.pure, pure] at h
        cases h
        refine ⟨hpure, hlt, ?_⟩
        exact UInt64.le_iff_toNat_le.mpr (by
          have := UInt64.lt_iff_toNat_lt.mp hlt
          have h1 : (1 : UInt64).toNat = 1 := rfl
          rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by
            have : len.toNat < 2^64 := len.toBitVec.isLt
            omega)]
          omega)
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
        dsimp only [SolanaM.require] at h
        split at h
        · dsimp only [SolanaM.pure, SolanaM.bind] at h
          cases hu32 : Borsh.readU32 base len (off + 1) err s1 with
          | err e st => rw [hu32] at h; cases h
          | ok res2 s2 =>
              rcases res2 with ⟨sLen, o2⟩
              rcases borsh_readU32_spec base len (off + 1) err s1 s2 sLen o2 hu32 with ⟨hs2, _, _, ho2⟩
              subst hs2; subst ho2
              rw [hu32] at h
              dsimp only [SolanaM.require] at h
              by_cases hmax : sLen.toUInt64 ≤ maxLen
              · simp only [hmax, decide_true, ↓reduceIte, SolanaM.pure, pure] at h
                by_cases hcond : (off + 1 + 4 + sLen.toUInt64 ≤ len && off + 1 + 4 ≤ off + 1 + 4 + sLen.toUInt64) = true
                · simp only [hcond, ↓reduceIte] at h
                  cases h
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                  exact ⟨hpure, hlt, hcond.1⟩
                · simp only [hcond, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h
                  cases h
              · simp only [hmax, decide_false, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h
                cases h
        · unfold SolanaM.fail at h; cases h

/-! ### 6. Capability & Isolation Proofs (`FreshPda`, `SpendingLimitFor`, `closeAccount`, `VaultExec`) -/

theorem i64Ge_refl (a : UInt64) : Helpers.i64Ge a a = true := by
  simp [Helpers.i64Ge]

theorem freshPda_requires_empty (sysProg pdaAcc : AccountView)
    (fresh : Effects.Init.FreshPda) (s s' : SvmState)
    (h : Effects.Init.validateFreshPda sysProg pdaAcc s = .ok fresh s') :
    s' = s ∧ s.readU64 (pdaAcc + ABI.accDataLenOffset) = 0 := by
  unfold Effects.Init.validateFreshPda at h
  dsimp only [bind, SolanaM.bind] at h
  cases hr : requireSystemProgram sysProg s with
  | err e st => rw [hr] at h; cases h
  | ok _ s1 =>
      have hs1 : s1 = s := by
        unfold requireSystemProgram at hr
        dsimp only [bind, SolanaM.bind] at hr
        cases hz : Helpers.isZero32 (AccountView.keyPtr sysProg) s with
        | err e st => rw [hz] at hr; cases hr
        | ok b s0 =>
            have hs0 : s0 = s := PureM.eq_state (isZero32_pure _) hz
            rw [hs0] at hz
            rw [hz] at hr
            dsimp only [SolanaM.require] at hr
            by_cases hb : b = true
            · simp only [hb, ↓reduceIte, SolanaM.pure, pure, AccountView.isExecutable,
                LeanSVM.rawLoadU8, bind, SolanaM.bind] at hr
              by_cases hex : (s.readU8 (sysProg + ABI.accIsExecutableOffset) != 0) = true
              · simp only [hex, ↓reduceIte] at hr
                cases hr; rfl
              · simp only [hex, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at hr
                cases hr
            · simp only [hb, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at hr
              cases hr
      rw [hs1] at hr
      rw [hr] at h
      dsimp only [AccountView.dataLen, LeanSVM.rawLoadU64, SolanaM.require, SolanaM.pure, pure] at h
      by_cases hlen : (s.readU64 (pdaAcc + ABI.accDataLenOffset) == 0) = true
      · simp only [hlen, ↓reduceIte, SolanaM.pure, pure] at h
        cases hz2 : Helpers.isZero32 (AccountView.ownerPtr pdaAcc) s with
        | err e st => rw [hz2] at h; cases h
        | ok b2 s2 =>
            have hs2 : s2 = s := PureM.eq_state (isZero32_pure _) hz2
            rw [hs2] at hz2
            rw [hz2] at h
            dsimp only at h
            by_cases hb2 : b2 = true
            · simp only [hb2, ↓reduceIte] at h
              cases h
              exact ⟨rfl, beq_iff_eq.mp hlen⟩
            · simp only [hb2, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h
              cases h
      · simp only [hlen, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h
        cases h

theorem closeAccount_requires_writable_non_aliased
    (acc dest : AccountView) (s s' : SvmState)
    (h : Effects.Close.closeAccount acc dest s = .ok () s') :
    s.readU8 (acc + ABI.accIsWritableOffset) ≠ 0 ∧
    s.readU8 (dest + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey s (acc + ABI.accKeyOffset) ≠ readPubkey s (dest + ABI.accKeyOffset) := by
  unfold Effects.Close.closeAccount at h
  dsimp only [bind, SolanaM.bind, AccountView.requireWritable, AccountView.isWritable,
    LeanSVM.rawLoadU8, SolanaM.require] at h
  by_cases hw1 : s.readU8 (acc + ABI.accIsWritableOffset) != 0
  · simp only [hw1, ↓reduceIte, SolanaM.pure, pure] at h
    by_cases hw2 : s.readU8 (dest + ABI.accIsWritableOffset) != 0
    · simp only [hw2, ↓reduceIte, SolanaM.pure, pure] at h
      cases hp : pubkeyEq (AccountView.keyPtr acc) (AccountView.keyPtr dest) s with
      | err e st => rw [hp] at h; cases h
      | ok eqb s1 =>
          have hs1 : s1 = s := PureM.eq_state (PureM.pubkeyEq _ _) hp
          rw [hs1] at hp
          rw [hp] at h
          dsimp only at h
          by_cases heq : (!eqb) = true
          · refine ⟨by simpa using hw1, by simpa using hw2, ?_⟩
            have hfalse : eqb = false := by simpa using heq
            have hiff := ((pubkeyEq_ok_iff (AccountView.keyPtr acc) (AccountView.keyPtr dest) eqb s s).mp hp).1
            intro hpk
            have hpk' : readPubkey s (AccountView.keyPtr acc) = readPubkey s (AccountView.keyPtr dest) := hpk
            simp [hpk'] at hiff
            rw [hiff] at hfalse
            cases hfalse
          · simp only [heq, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h
            cases h
    · simp only [hw2, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h
      cases h
  · simp only [hw1, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h
    cases h

theorem spendingLimitFor_requires_owner_disc_multisig
    (slAcc multisig : AccountView) (progId : Ptr)
    (sl : Effects.SpendingLimit.SpendingLimitFor) (s s' : SvmState)
    (h : Effects.SpendingLimit.validateSpendingLimitFor slAcc multisig progId s = .ok sl s') :
    readPubkey s (slAcc + ABI.accOwnerOffset) = readPubkey s progId ∧
    s.readU64 (AccountView.dataPtr slAcc + Effects.SpendingLimit.SpendingAcc.offDisc) =
      Discriminators.accSpendingLimit ∧
    readPubkey s (AccountView.dataPtr slAcc + Effects.SpendingLimit.SpendingAcc.offMultisig) =
      readPubkey s (multisig + ABI.accKeyOffset) := by
  unfold Effects.SpendingLimit.validateSpendingLimitFor at h
  dsimp only [bind, SolanaM.bind] at h
  cases ho : pubkeyEq (AccountView.ownerPtr slAcc) progId s with
  | err e st => rw [ho] at h; cases h
  | ok bOwn s1 =>
      have hs1 : s1 = s := PureM.eq_state (PureM.pubkeyEq _ _) ho
      rw [hs1] at ho
      rw [ho] at h
      dsimp only [SolanaM.require] at h
      by_cases hbOwn : bOwn = true
      · simp only [hbOwn, ↓reduceIte, SolanaM.pure, pure, AccountView.dataLen, LeanSVM.rawLoadU64] at h
        by_cases hlen : Effects.SpendingLimit.SpendingAcc.offMembers + 4 ≤ s.readU64 (slAcc + ABI.accDataLenOffset)
        · simp only [hlen, decide_true, ↓reduceIte, SolanaM.pure, AccountView.readDataU64, LeanSVM.rawLoadU64] at h
          by_cases hdisc :
              (s.readU64 (slAcc + (ABI.accDataOffset + Effects.SpendingLimit.SpendingAcc.offDisc)) ==
                  Discriminators.accSpendingLimit) =
                true
          · simp only [hdisc, ↓reduceIte, SolanaM.pure] at h
            cases hm : pubkeyEq (AccountView.dataPtr slAcc + Effects.SpendingLimit.SpendingAcc.offMultisig)
                          (AccountView.keyPtr multisig) s with
            | err e st => rw [hm] at h; cases h
            | ok bMs s2 =>
                have hs2 : s2 = s := PureM.eq_state (PureM.pubkeyEq _ _) hm
                rw [hs2] at hm
                rw [hm] at h
                dsimp only at h
                by_cases hbMs : bMs = true
                · simp only [hbMs, ↓reduceIte, SolanaM.pure, LeanSVM.rawLoadU8] at h
                  cases hv : Effects.SpendingLimit.verifySpendingLimitPda (AccountView.keyPtr slAcc)
                                (AccountView.keyPtr multisig)
                                (AccountView.dataPtr slAcc + Effects.SpendingLimit.SpendingAcc.offCreateKey)
                                progId (s.readU8 (AccountView.dataPtr slAcc + Effects.SpendingLimit.SpendingAcc.offBump)) s with
                  | err e st => rw [hv] at h; cases h
                  | ok _ s3 =>
                      rw [hv] at h
                      cases h
                      have hOwnIff := ((pubkeyEq_ok_iff (AccountView.ownerPtr slAcc) progId bOwn s s).mp ho).1
                      rw [hbOwn] at hOwnIff
                      have hMsIff := ((pubkeyEq_ok_iff (AccountView.dataPtr slAcc + Effects.SpendingLimit.SpendingAcc.offMultisig)
                                      (AccountView.keyPtr multisig) bMs s s).mp hm).1
                      rw [hbMs] at hMsIff
                      exact ⟨of_decide_eq_true hOwnIff.symm, by simpa [AccountView.dataPtr] using beq_iff_eq.mp hdisc,
                        of_decide_eq_true hMsIff.symm⟩
                · simp only [hbMs, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h
                  cases h
          · simp only [hdisc, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h
            cases h
        · simp only [hlen, decide_false, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h
          cases h
      · simp only [hbOwn, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h
        cases h

theorem validateMsgAccounts_static_key_bound
    (staticKeysPtr msgAccsPtr pdaKeysPtr : Ptr)
    (numKeys totalWritableLookups numMsgAccs numPdaSigners : UInt64)
    (numSigners numWritableSigned numWritableUnsigned : UInt8)
    (i : UInt64) (s s' : SvmState)
    (hi : i < numMsgAccs) (hstatic : i < numKeys)
    (h : Effects.VaultExec.validateMsgAccounts staticKeysPtr msgAccsPtr pdaKeysPtr
          numKeys totalWritableLookups numMsgAccs numPdaSigners
          numSigners numWritableSigned numWritableUnsigned i s = .ok () s') :
    let acc := s.readU64 (msgAccsPtr + i * 8)
    readPubkey s (acc + ABI.accKeyOffset) = readPubkey s (staticKeysPtr + i * 32) := by
  unfold Effects.VaultExec.validateMsgAccounts at h
  simp only [hi, hstatic, ↓reduceDIte, ↓reduceIte, bind, SolanaM.bind, LeanSVM.rawLoadU64] at h
  cases heq : pubkeyEq (AccountView.keyPtr (s.readU64 (msgAccsPtr + i * 8))) (staticKeysPtr + i * 32) s with
  | err e st => rw [heq] at h; cases h
  | ok b s1 =>
      have hs1 : s1 = s := PureM.eq_state (PureM.pubkeyEq _ _) heq
      rw [hs1] at heq
      rw [heq] at h
      dsimp only [SolanaM.require] at h
      by_cases hb : b = true
      · have hiff := ((pubkeyEq_ok_iff _ _ b s s).mp heq).1
        rw [hb] at hiff
        exact of_decide_eq_true hiff.symm
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h
        cases h

private theorem matchesAnyPdaKey_pure
    (keyPtr pdaKeysPtr : Ptr) (idx count : UInt64) :
    PureM (Effects.VaultExec.matchesAnyPdaKey keyPtr pdaKeysPtr idx count) := by
  intro s v s' h
  unfold Effects.VaultExec.matchesAnyPdaKey at h
  by_cases hlt : idx < count
  · simp only [hlt, ↓reduceDIte, bind, SolanaM.bind] at h
    cases heq : pubkeyEq keyPtr (pdaKeysPtr + idx * 32) s with
    | err e st => rw [heq] at h; cases h
    | ok b s1 =>
        have hs1 : s1 = s := PureM.eq_state (PureM.pubkeyEq _ _) heq
        rw [hs1] at heq; rw [heq] at h; dsimp only at h
        by_cases hb : b = true
        · simp only [hb, ↓reduceIte, SolanaM.pure, pure] at h
          cases h; rfl
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
          exact matchesAnyPdaKey_pure keyPtr pdaKeysPtr (idx + 1) count s v s' h
  · simp only [hlt, ↓reduceDIte, SolanaM.pure, pure] at h
    cases h; rfl
termination_by count.toNat - idx.toNat
decreasing_by
  have hlt' : idx.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp hlt
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hsz : count.toNat < UInt64.size := count.toBitVec.isLt
  have hszVal : UInt64.size = 18446744073709551616 := rfl
  have hadd : (idx + 1).toNat = idx.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem validateMsgAccounts_step
    (staticKeysPtr msgAccsPtr pdaKeysPtr : Ptr)
    (numKeys totalWritableLookups numMsgAccs numPdaSigners : UInt64)
    (numSigners numWritableSigned numWritableUnsigned : UInt8)
    (i : UInt64) (s s' : SvmState)
    (hi : i < numMsgAccs)
    (h : Effects.VaultExec.validateMsgAccounts staticKeysPtr msgAccsPtr pdaKeysPtr
          numKeys totalWritableLookups numMsgAccs numPdaSigners
          numSigners numWritableSigned numWritableUnsigned i s = .ok () s') :
    Effects.VaultExec.validateMsgAccounts staticKeysPtr msgAccsPtr pdaKeysPtr
      numKeys totalWritableLookups numMsgAccs numPdaSigners
      numSigners numWritableSigned numWritableUnsigned (i + 1) s = .ok () s' := by
  unfold Effects.VaultExec.validateMsgAccounts at h
  simp only [hi, ↓reduceDIte, bind, SolanaM.bind, LeanSVM.rawLoadU64] at h
  by_cases hst : i < numKeys
  · simp only [hst, decide_true, ↓reduceIte] at h
    dsimp only [SolanaM.bind] at h
    cases hq : pubkeyEq (AccountView.keyPtr (s.readU64 (msgAccsPtr + i * 8))) (staticKeysPtr + i * 32) s with
    | err e st => rw [hq] at h; cases h
    | ok b s1 =>
        have hs1 : s1 = s := PureM.eq_state (PureM.pubkeyEq _ _) hq
        rw [hs1] at hq; rw [hq] at h; dsimp only [SolanaM.require] at h
        by_cases hb : b = true
        · simp only [hb, ↓reduceIte, SolanaM.pure] at h
          by_cases hw :
              (if i < numSigners.toUInt64 then i < numWritableSigned.toUInt64
               else i - numSigners.toUInt64 < numWritableUnsigned.toUInt64)
          · simp only [hw, ↓reduceIte] at h
            dsimp only [SolanaM.bind] at h
            cases hr : (AccountView.requireWritable (s.readU64 (msgAccsPtr + i * 8))) s with
            | err e st => rw [hr] at h; cases h
            | ok _ s2 =>
                have hs2 : s2 = s := PureM.eq_state (PureM.requireWritable _) hr
                rw [hs2] at hr; rw [hr] at h
                by_cases hsig : (true && decide (i < numSigners.toUInt64)) = true
                · simp only [hsig, ↓reduceIte] at h
                  dsimp only [SolanaM.bind] at h
                  cases hs : AccountView.isSigner (s.readU64 (msgAccsPtr + i * 8)) s with
                  | err e st => rw [hs] at h; cases h
                  | ok outerSig s3 =>
                      have hs3 : s3 = s := PureM.eq_state (PureM.isSigner _) hs
                      rw [hs3] at hs; rw [hs] at h; dsimp only at h
                      by_cases ho : (!outerSig) = true
                      · simp only [ho, ↓reduceIte] at h
                        dsimp only [SolanaM.bind] at h
                        cases hm : Effects.VaultExec.matchesAnyPdaKey
                            (AccountView.keyPtr (s.readU64 (msgAccsPtr + i * 8))) pdaKeysPtr 0 numPdaSigners s with
                        | err e st => rw [hm] at h; cases h
                        | ok pdaSig s4 =>
                            have hs4 : s4 = s := PureM.eq_state (matchesAnyPdaKey_pure _ _ _ _) hm
                            rw [hs4] at hm; rw [hm] at h; dsimp only [SolanaM.require] at h
                            by_cases hp : pdaSig = true
                            · simp only [hp, ↓reduceIte, SolanaM.pure] at h; exact h
                            · simp only [hp, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h; cases h
                      · simp only [ho, Bool.false_eq_true, ↓reduceIte] at h; exact h
                · simp only [hsig, Bool.false_eq_true, ↓reduceIte] at h; exact h
          · simp only [hw, ↓reduceIte] at h
            by_cases hsig : (true && decide (i < numSigners.toUInt64)) = true
            · simp only [hsig, ↓reduceIte] at h
              dsimp only [SolanaM.bind] at h
              cases hs : AccountView.isSigner (s.readU64 (msgAccsPtr + i * 8)) s with
              | err e st => rw [hs] at h; cases h
              | ok outerSig s3 =>
                  have hs3 : s3 = s := PureM.eq_state (PureM.isSigner _) hs
                  rw [hs3] at hs; rw [hs] at h; dsimp only at h
                  by_cases ho : (!outerSig) = true
                  · simp only [ho, ↓reduceIte] at h
                    dsimp only [SolanaM.bind] at h
                    cases hm : Effects.VaultExec.matchesAnyPdaKey
                        (AccountView.keyPtr (s.readU64 (msgAccsPtr + i * 8))) pdaKeysPtr 0 numPdaSigners s with
                    | err e st => rw [hm] at h; cases h
                    | ok pdaSig s4 =>
                        have hs4 : s4 = s := PureM.eq_state (matchesAnyPdaKey_pure _ _ _ _) hm
                        rw [hs4] at hm; rw [hm] at h; dsimp only [SolanaM.require] at h
                        by_cases hp : pdaSig = true
                        · simp only [hp, ↓reduceIte, SolanaM.pure] at h; exact h
                        · simp only [hp, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h; cases h
                  · simp only [ho, Bool.false_eq_true, ↓reduceIte] at h; exact h
            · simp only [hsig, Bool.false_eq_true, ↓reduceIte] at h; exact h
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h; cases h
  · simp only [hst, decide_false, Bool.false_eq_true, Bool.false_and, ↓reduceIte] at h
    by_cases hw : i < numKeys + totalWritableLookups
    · simp only [hw, ↓reduceIte] at h
      dsimp only [SolanaM.bind] at h
      cases hr : (AccountView.requireWritable (s.readU64 (msgAccsPtr + i * 8))) s with
      | err e st => rw [hr] at h; cases h
      | ok _ s2 =>
          have hs2 : s2 = s := PureM.eq_state (PureM.requireWritable _) hr
          rw [hs2] at hr; rw [hr] at h; exact h
    · simp only [hw, ↓reduceIte] at h; exact h

theorem validateMsgAccounts_pure
    (staticKeysPtr msgAccsPtr pdaKeysPtr : Ptr)
    (numKeys totalWritableLookups numMsgAccs numPdaSigners : UInt64)
    (numSigners numWritableSigned numWritableUnsigned : UInt8)
    (i : UInt64) :
    PureM (Effects.VaultExec.validateMsgAccounts staticKeysPtr msgAccsPtr pdaKeysPtr
            numKeys totalWritableLookups numMsgAccs numPdaSigners
            numSigners numWritableSigned numWritableUnsigned i) := by
  intro s v s' h
  by_cases hi : i < numMsgAccs
  · have hnext := validateMsgAccounts_step staticKeysPtr msgAccsPtr pdaKeysPtr
      numKeys totalWritableLookups numMsgAccs numPdaSigners
      numSigners numWritableSigned numWritableUnsigned i s s' hi h
    exact validateMsgAccounts_pure staticKeysPtr msgAccsPtr pdaKeysPtr
      numKeys totalWritableLookups numMsgAccs numPdaSigners
      numSigners numWritableSigned numWritableUnsigned (i + 1) s v s' hnext
  · unfold Effects.VaultExec.validateMsgAccounts at h
    simp only [hi, ↓reduceDIte, SolanaM.pure, pure] at h
    cases h; rfl
termination_by numMsgAccs.toNat - i.toNat
decreasing_by
  have hlt : i.toNat < numMsgAccs.toNat := UInt64.lt_iff_toNat_lt.mp hi
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hsz : numMsgAccs.toNat < UInt64.size := numMsgAccs.toBitVec.isLt
  have hszVal : UInt64.size = 18446744073709551616 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

theorem validateMsgAccounts_all_static_keys_bound
    (staticKeysPtr msgAccsPtr pdaKeysPtr : Ptr)
    (numKeys totalWritableLookups numMsgAccs numPdaSigners : UInt64)
    (numSigners numWritableSigned numWritableUnsigned : UInt8)
    (i j : UInt64) (s s' : SvmState)
    (hle : i ≤ j) (hj : j < numMsgAccs) (hstatic : j < numKeys)
    (h : Effects.VaultExec.validateMsgAccounts staticKeysPtr msgAccsPtr pdaKeysPtr
          numKeys totalWritableLookups numMsgAccs numPdaSigners
          numSigners numWritableSigned numWritableUnsigned i s = .ok () s') :
    let acc := s.readU64 (msgAccsPtr + j * 8)
    readPubkey s (acc + ABI.accKeyOffset) = readPubkey s (staticKeysPtr + j * 32) := by
  by_cases hij : i = j
  · subst hij
    exact validateMsgAccounts_static_key_bound staticKeysPtr msgAccsPtr pdaKeysPtr
      numKeys totalWritableLookups numMsgAccs numPdaSigners
      numSigners numWritableSigned numWritableUnsigned i s s' hj hstatic h
  · have hi : i < numMsgAccs := UInt64.lt_of_le_of_lt hle hj
    have hlt_ij : i < j := UInt64.lt_iff_le_and_ne.mpr ⟨hle, hij⟩
    have hlt_in : i.toNat < numMsgAccs.toNat := UInt64.lt_iff_toNat_lt.mp hi
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hsz : numMsgAccs.toNat < UInt64.size := numMsgAccs.toBitVec.isLt
    have hszVal : UInt64.size = 18446744073709551616 := rfl
    have hadd : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
    have hle' : i + 1 ≤ j := by
      rw [UInt64.le_iff_toNat_le, hadd]
      exact UInt64.lt_iff_toNat_lt.mp hlt_ij
    have hnext := validateMsgAccounts_step staticKeysPtr msgAccsPtr pdaKeysPtr
      numKeys totalWritableLookups numMsgAccs numPdaSigners
      numSigners numWritableSigned numWritableUnsigned i s s' hi h
    exact validateMsgAccounts_all_static_keys_bound staticKeysPtr msgAccsPtr pdaKeysPtr
      numKeys totalWritableLookups numMsgAccs numPdaSigners
      numSigners numWritableSigned numWritableUnsigned (i + 1) j s s' hle' hj hstatic hnext
termination_by numMsgAccs.toNat - i.toNat
decreasing_by
  have _hlt : i.toNat < numMsgAccs.toNat := UInt64.lt_iff_toNat_lt.mp hi
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have _hsz : numMsgAccs.toNat < UInt64.size := numMsgAccs.toBitVec.isLt
  have hszVal : UInt64.size = 18446744073709551616 := rfl
  have _hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

/-- End-to-end binding of a validated static CPI target program ID to `CPI.writeInstruction`. -/
theorem validated_cpi_instruction_program_bound
    (staticKeysPtr msgAccsPtr pdaKeysPtr : Ptr)
    (numKeys totalWritableLookups numMsgAccs numPdaSigners : UInt64)
    (numSigners numWritableSigned numWritableUnsigned : UInt8)
    (progAccIdx : UInt64) (ixPtr metasPtr numIxAccs dataPtr dataLen : UInt64)
    (s sVal sPre sPost : SvmState)
    (hprog : progAccIdx < numMsgAccs) (hstatic : progAccIdx < numKeys)
    (hNW : ixPtr.toNat + 40 ≤ 2 ^ 64)
    (hVal : Effects.VaultExec.validateMsgAccounts staticKeysPtr msgAccsPtr pdaKeysPtr
              numKeys totalWritableLookups numMsgAccs numPdaSigners
              numSigners numWritableSigned numWritableUnsigned 0 s = .ok () sVal)
    (hWr : CPI.writeInstruction ixPtr (AccountView.keyPtr (s.readU64 (msgAccsPtr + progAccIdx * 8)))
             metasPtr numIxAccs dataPtr dataLen sPre = .ok () sPost) :
    readPubkey s (sPost.readU64 ixPtr) = readPubkey s (staticKeysPtr + progAccIdx * 32) ∧
    sPost.readU64 (ixPtr + 8) = metasPtr ∧
    sPost.readU64 (ixPtr + 16) = numIxAccs ∧
    sPost.readU64 (ixPtr + 24) = dataPtr ∧
    sPost.readU64 (ixPtr + 32) = dataLen := by
  have hKey := validateMsgAccounts_all_static_keys_bound staticKeysPtr msgAccsPtr pdaKeysPtr
    numKeys totalWritableLookups numMsgAccs numPdaSigners
    numSigners numWritableSigned numWritableUnsigned 0 progAccIdx s sVal
    UInt64.zero_le hprog hstatic hVal
  have hSpec := writeInstruction_ok_spec ixPtr
    (AccountView.keyPtr (s.readU64 (msgAccsPtr + progAccIdx * 8)))
    metasPtr numIxAccs dataPtr dataLen sPre sPost hNW hWr
  rcases hSpec with ⟨_, _, _, _, hPk, hMp, hNm, hDp, hDl, _⟩
  refine ⟨?_, hMp, hNm, hDp, hDl⟩
  rw [hPk]
  exact hKey

/-- End-to-end binding of a validated static CPI account meta (key pointer + writable/signer flags)
    to `CPI.writeMeta`. -/
theorem validated_cpi_meta_bound
    (staticKeysPtr msgAccsPtr pdaKeysPtr : Ptr)
    (numKeys totalWritableLookups numMsgAccs numPdaSigners : UInt64)
    (numSigners numWritableSigned numWritableUnsigned : UInt8)
    (accIdx : UInt64) (metaPtr : Ptr) (w sg : UInt8)
    (s sVal sPre sPost : SvmState)
    (hacc : accIdx < numMsgAccs) (hstatic : accIdx < numKeys)
    (hNW : metaPtr.toNat + 16 ≤ 2 ^ 64)
    (hVal : Effects.VaultExec.validateMsgAccounts staticKeysPtr msgAccsPtr pdaKeysPtr
              numKeys totalWritableLookups numMsgAccs numPdaSigners
              numSigners numWritableSigned numWritableUnsigned 0 s = .ok () sVal)
    (hWr : CPI.writeMeta metaPtr (s.readU64 (msgAccsPtr + accIdx * 8)) w sg sPre = .ok () sPost) :
    readPubkey s (sPost.readU64 metaPtr) = readPubkey s (staticKeysPtr + accIdx * 32) ∧
    sPost.mem (metaPtr + 8) = w ∧
    sPost.mem (metaPtr + 9) = sg := by
  have hKey := validateMsgAccounts_all_static_keys_bound staticKeysPtr msgAccsPtr pdaKeysPtr
    numKeys totalWritableLookups numMsgAccs numPdaSigners
    numSigners numWritableSigned numWritableUnsigned 0 accIdx s sVal
    UInt64.zero_le hacc hstatic hVal
  have hSpec := writeMeta_ok_spec metaPtr (s.readU64 (msgAccsPtr + accIdx * 8)) w sg sPre sPost hNW hWr
  rcases hSpec with ⟨_, _, _, _, hPk, hW, hSg, _⟩
  refine ⟨?_, hW, hSg⟩
  rw [hPk]
  exact hKey

/-! ### 7. Handler-Level Pre-State & Close-Guard Theorems (`multisigRemoveSpendingLimit`, `multisigCreateV2`) -/

/-- `StackWrites budget hi m` states that when `budget ≤ s.stackSp ≤ hi`, any successful
    execution `m s = .ok a s'` uses at most `budget` bytes of stack and leaves all memory
    at addresses `≥ hi` completely unchanged. -/
def StackWrites {α : Type} (budget hi : UInt64) (m : SolanaM α) : Prop :=
  ∀ s a s', budget ≤ s.stackSp → s.stackSp ≤ hi → m s = .ok a s' →
    s.stackSp - budget ≤ s'.stackSp ∧ s'.stackSp ≤ s.stackSp ∧
    ∀ addr, hi ≤ addr → s'.mem addr = s.mem addr

theorem stackWrites_pureM {α : Type} {m : SolanaM α} (hp : PureM m) (budget hi : UInt64) :
    StackWrites budget hi m := by
  intro s a s' hlo _ hok
  have hs := PureM.eq_state hp hok
  subst hs
  exact ⟨UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_sub_of_le _ _ hlo]; omega),
    UInt64.le_refl _, fun _ _ => rfl⟩

theorem stackWrites_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {b1 b2 hi : UInt64}
    (hm : StackWrites b1 hi m) (hf : ∀ a, StackWrites b2 hi (f a))
    (hsum : b1.toNat + b2.toNat < 2 ^ 64) :
    StackWrites (b1 + b2) hi (m >>= f) := by
  intro s b s' hlo hhi hok
  dsimp only [bind, SolanaM.bind] at hok
  cases h1 : m s with
  | err e st => rw [h1] at hok; cases hok
  | ok a s1 =>
      rw [h1] at hok
      have hb1_le : b1 ≤ s.stackSp := UInt64.le_trans (UInt64.le_iff_toNat_le.mpr (by
        have := UInt64.le_iff_toNat_le.mp hlo
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt hsum] at this
        omega)) (UInt64.le_refl _)
      rcases hm s a s1 hb1_le hhi h1 with ⟨hs1_lo, hs1_hi, hmem1⟩
      have hb2_le : b2 ≤ s1.stackSp := by
        rw [UInt64.le_iff_toNat_le]
        have hloN := UInt64.le_iff_toNat_le.mp hlo
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt hsum] at hloN
        have hs1N := UInt64.le_iff_toNat_le.mp hs1_lo
        have hsubN : (s.stackSp - b1).toNat = s.stackSp.toNat - b1.toNat :=
          UInt64.toNat_sub_of_le _ _ hb1_le
        omega
      have hs1_hi' : s1.stackSp ≤ hi := UInt64.le_trans hs1_hi hhi
      rcases hf a s1 b s' hb2_le hs1_hi' hok with ⟨hs2_lo, hs2_hi, hmem2⟩
      refine ⟨?_, UInt64.le_trans hs2_hi hs1_hi, fun addr haddr => ?_⟩
      · rw [UInt64.le_iff_toNat_le]
        have hloN := UInt64.le_iff_toNat_le.mp hlo
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt hsum] at hloN
        have hsub12 : (s.stackSp - (b1 + b2)).toNat = s.stackSp.toNat - (b1.toNat + b2.toNat) := by
          rw [UInt64.toNat_sub_of_le _ _ hlo, UInt64.toNat_add, Nat.mod_eq_of_lt hsum]
        have hsub1 : (s.stackSp - b1).toNat = s.stackSp.toNat - b1.toNat :=
          UInt64.toNat_sub_of_le _ _ hb1_le
        have hsub2 : (s1.stackSp - b2).toNat = s1.stackSp.toNat - b2.toNat :=
          UInt64.toNat_sub_of_le _ _ hb2_le
        have hs1N := UInt64.le_iff_toNat_le.mp hs1_lo
        have hs2N := UInt64.le_iff_toNat_le.mp hs2_lo
        omega
      · exact (hmem2 addr haddr).trans (hmem1 addr haddr)

theorem stackWrites_weaken {α : Type} {b1 b2 hi : UInt64} {m : SolanaM α}
    (hle : b1 ≤ b2) (hm : StackWrites b1 hi m) : StackWrites b2 hi m := by
  intro s a s' hlo hhi hok
  rcases hm s a s' (UInt64.le_trans hle hlo) hhi hok with ⟨h1, h2, h3⟩
  refine ⟨UInt64.le_trans ?_ h1, h2, h3⟩
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ hlo, UInt64.toNat_sub_of_le _ _ (UInt64.le_trans hle hlo)]
  have := UInt64.le_iff_toNat_le.mp hle
  omega

theorem stackWrites_rawStackAlloc (size aligned hi : UInt64)
    (halign : aligned = (size + 7) &&& 0xFFFFFFFFFFFFFFF8) :
    StackWrites aligned hi (LeanSVM.rawStackAlloc size) := by
  intro s a s' hlo _ hok
  unfold LeanSVM.rawStackAlloc at hok
  cases hok
  dsimp only
  rw [← halign]
  exact ⟨UInt64.le_refl _, UInt64.le_iff_toNat_le.mpr (by
    rw [UInt64.toNat_sub_of_le _ _ hlo]; omega), fun _ _ => rfl⟩

theorem stackWrites_rawStoreU8 (ptr : Ptr) (v : UInt8) (hi : UInt64)
    (hlt : ptr < hi) :
    StackWrites 0 hi (LeanSVM.rawStoreU8 ptr v) := by
  intro s a s' _ _ hok
  have hs' := (rawStoreU8_ok_iff ptr v a s s').mp hok
  subst hs'
  refine ⟨UInt64.le_iff_toNat_le.mpr (by simp), UInt64.le_refl _, fun addr haddr => ?_⟩
  apply mem_writeU8_outside s ptr addr v
  intro ⟨h1, _⟩
  have haddrn := UInt64.le_iff_toNat_le.mp haddr
  have hltn := UInt64.lt_iff_toNat_lt.mp hlt
  have h1n : (1 : UInt64).toNat = 1 := rfl
  omega

theorem stackWrites_rawStoreU16 (ptr : Ptr) (v : UInt16) (hi : UInt64)
    (hhi : ptr.toNat + 2 ≤ hi.toNat) :
    StackWrites 0 hi (LeanSVM.rawStoreU16 ptr v) := by
  intro s a s' _ _ hok
  have hsz : ptr.toNat + 2 ≤ 2 ^ 64 := Nat.le_trans hhi (Nat.le_of_lt hi.toBitVec.isLt)
  have hs' := (rawStoreU16_ok_iff ptr v a s s').mp hok
  subst hs'
  refine ⟨UInt64.le_iff_toNat_le.mpr (by simp), UInt64.le_refl _, fun addr haddr => ?_⟩
  apply mem_writeU16_outside s ptr addr v hsz
  intro ⟨_, h2⟩
  have ha := UInt64.le_iff_toNat_le.mp haddr
  have h2n : (2 : UInt64).toNat = 2 := rfl
  omega

theorem stackWrites_rawStoreU32 (ptr : Ptr) (v : UInt32) (hi : UInt64)
    (hhi : ptr.toNat + 4 ≤ hi.toNat) :
    StackWrites 0 hi (LeanSVM.rawStoreU32 ptr v) := by
  intro s a s' _ _ hok
  have hsz : ptr.toNat + 4 ≤ 2 ^ 64 := Nat.le_trans hhi (Nat.le_of_lt hi.toBitVec.isLt)
  have hs' := (rawStoreU32_ok_iff ptr v a s s').mp hok
  subst hs'
  refine ⟨UInt64.le_iff_toNat_le.mpr (by simp), UInt64.le_refl _, fun addr haddr => ?_⟩
  apply mem_writeU32_outside s ptr addr v hsz
  intro ⟨_, h2⟩
  have ha := UInt64.le_iff_toNat_le.mp haddr
  have h4n : (4 : UInt64).toNat = 4 := rfl
  omega

theorem stackWrites_rawStoreU64 (ptr v hi : UInt64)
    (hhi : ptr.toNat + 8 ≤ hi.toNat) :
    StackWrites 0 hi (LeanSVM.rawStoreU64 ptr v) := by
  intro s a s' _ _ hok
  have hsz : ptr.toNat + 8 ≤ 2 ^ 64 := Nat.le_trans hhi (Nat.le_of_lt hi.toBitVec.isLt)
  have hs' := (rawStoreU64_ok_iff ptr v a s s').mp hok
  subst hs'
  refine ⟨UInt64.le_iff_toNat_le.mpr (by simp), UInt64.le_refl _, fun addr haddr => ?_⟩
  apply mem_writeU64_outside_span s ptr addr v hsz
  intro ⟨_, h2⟩
  have ha := UInt64.le_iff_toNat_le.mp haddr
  have h8n : (8 : UInt64).toNat = 8 := rfl
  omega

theorem stackWrites_sha256 (slices len outPtr hi : UInt64)
    (hhi : outPtr.toNat + 32 ≤ hi.toNat) :
    StackWrites 0 hi (LeanSVM.sha256 slices len outPtr) := by
  intro s rc s' _ _ hok
  unfold LeanSVM.sha256 at hok
  by_cases hcond : (outPtr == 0 || len != 0 && slices == 0 || decide (len > 20000)) = true
  · unfold LeanSVM.sysSha256 at hok
    simp only [hcond, ↓reduceIte] at hok
    cases hok
    exact ⟨UInt64.le_iff_toNat_le.mpr (by simp), UInt64.le_refl _, fun _ _ => rfl⟩
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq,
      not_or, not_and] at hcond
    rcases hcond with ⟨⟨hout0, hargs⟩, hlen⟩
    have hlen' : len ≤ 20000 := UInt64.le_iff_toNat_le.mpr (by
      have := mt UInt64.lt_iff_toNat_lt.mpr hlen
      omega)
    have hsz : outPtr.toNat + 32 ≤ 2 ^ 64 := Nat.le_trans hhi (Nat.le_of_lt hi.toBitVec.isLt)
    have hsp := (sysSha256_spec slices len outPtr s).2 hout0
      (by by_cases hl : len = 0; exact Or.inl hl; exact Or.inr (hargs hl)) hlen' hsz
    rcases hsp with ⟨s'', hstep, _, hmem⟩
    rw [hstep] at hok
    cases hok
    have hs'_sp : s'.stackSp = s.stackSp := by
      unfold LeanSVM.sysSha256 at hstep
      split at hstep
      · cases hstep
      · cases hstep; rfl
    refine ⟨UInt64.le_iff_toNat_le.mpr (by rw [hs'_sp]; simp),
      by rw [hs'_sp]; exact UInt64.le_refl _, fun addr haddr => ?_⟩
    apply hmem addr
    right
    have ha := UInt64.le_iff_toNat_le.mp haddr
    omega

theorem stackWrites_bind_zero {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {hi : UInt64}
    (hm : StackWrites 0 hi m) (hf : ∀ a, StackWrites 0 hi (f a)) :
    StackWrites 0 hi (m >>= f) :=
  stackWrites_bind hm hf (by decide)

theorem writePdaMarker_stackWrites (ptr hi : Ptr)
    (hhi : ptr.toNat + 21 ≤ hi.toNat) :
    StackWrites 0 hi (Seeds.writePdaMarker ptr) := by
  unfold Seeds.writePdaMarker
  have hsz : hi.toNat < 2 ^ 64 := hi.toBitVec.isLt
  have hlt (k w : Nat) (hk : k + w ≤ 21) : (ptr + UInt64.ofNat k).toNat + w ≤ hi.toNat := by
    have : (UInt64.ofNat k).toNat = k := Nat.mod_eq_of_lt (by omega)
    rw [UInt64.toNat_add, this, Nat.mod_eq_of_lt (by omega)]
    omega
  refine stackWrites_bind_zero (stackWrites_rawStoreU64 _ _ hi (by simpa using hlt 0 8 (by omega))) (fun _ => ?_)
  refine stackWrites_bind_zero (stackWrites_rawStoreU64 _ _ hi (hlt 8 8 (by omega))) (fun _ => ?_)
  refine stackWrites_bind_zero (stackWrites_rawStoreU32 _ _ hi (hlt 16 4 (by omega))) (fun _ => ?_)
  exact stackWrites_rawStoreU8 _ _ hi (UInt64.lt_iff_toNat_lt.mpr (hlt 20 1 (by omega)))

theorem writeShaSlice_stackWrites (arrPtr idx sPtr sLen hi : Ptr)
    (hhi : arrPtr.toNat + idx.toNat * 16 + 16 ≤ hi.toNat) :
    StackWrites 0 hi (Seeds.writeShaSlice arrPtr idx sPtr sLen) := by
  unfold Seeds.writeShaSlice
  have hsz : hi.toNat < 2 ^ 64 := hi.toBitVec.isLt
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hm : (idx * 16).toNat = idx.toNat * 16 := by
    rw [UInt64.toNat_mul, h16, Nat.mod_eq_of_lt (by omega)]
  have h1 : (arrPtr + idx * 16).toNat + 8 ≤ hi.toNat := by
    rw [UInt64.toNat_add, hm, Nat.mod_eq_of_lt (by omega)]
    omega
  have h2 : (arrPtr + idx * 16 + 8).toNat + 8 ≤ hi.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_add, hm, h8,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  exact stackWrites_bind_zero (stackWrites_rawStoreU64 _ _ hi h1) (fun _ => stackWrites_rawStoreU64 _ _ hi h2)

theorem verifyMultisigPda_stackWrites
    (expectedKeyPtr createKeyPtr progIdPtr : Ptr) (bump : UInt8) (hi : UInt64) :
    StackWrites 160 hi (Seeds.verifyMultisigPda expectedKeyPtr createKeyPtr progIdPtr bump) := by
  intro s _ s' hlo hhi hok
  unfold Seeds.verifyMultisigPda at hok
  dsimp only [bind, SolanaM.bind] at hok
  cases h0 : rawStackAlloc 160 s with
  | err e st => rw [h0] at hok; cases hok
  | ok buf s0 =>
      have h160 : (160 : UInt64) = (160 + 7) &&& 0xFFFFFFFFFFFFFFF8 := rfl
      have hsw0 := stackWrites_rawStackAlloc 160 160 hi h160.symm s buf s0 hlo hhi h0
      have h0eq : buf = s.stackSp - 160 ∧ s0 = { s with stackSp := s.stackSp - 160 } := by
        unfold rawStackAlloc at h0
        cases h0
        exact ⟨rfl, rfl⟩
      rcases h0eq with ⟨hbuf_eq, hs0_eq⟩
      rw [h0] at hok
      dsimp only at hok
      have hbuf_hi : buf.toNat + 160 ≤ hi.toNat := by
        have hloN := UInt64.le_iff_toNat_le.mp hlo
        have hhiN := UInt64.le_iff_toNat_le.mp hhi
        have h160N : (160 : UInt64).toNat = 160 := rfl
        rw [hbuf_eq, UInt64.toNat_sub_of_le _ _ hlo, h160N]
        omega
      have hsz : hi.toNat < 2 ^ 64 := hi.toBitVec.isLt
      have hlt (k w : Nat) (hk : k + w ≤ 160) : (buf + UInt64.ofNat k).toNat + w ≤ hi.toNat := by
        have : (UInt64.ofNat k).toNat = k := Nat.mod_eq_of_lt (by omega)
        rw [UInt64.toNat_add, this, Nat.mod_eq_of_lt (by omega)]
        omega
      have hrest : StackWrites 0 hi (do
          rawStoreU64 buf Seeds.tagMultisig
          rawStoreU8 (buf + 8) bump
          Seeds.writePdaMarker (buf + 9)
          let outPtr := buf + 32
          let slices := buf + 64
          Seeds.writeShaSlice slices 0 buf 8
          Seeds.writeShaSlice slices 1 buf 8
          Seeds.writeShaSlice slices 2 createKeyPtr 32
          Seeds.writeShaSlice slices 3 (buf + 8) 1
          Seeds.writeShaSlice slices 4 progIdPtr 32
          Seeds.writeShaSlice slices 5 (buf + 9) 21
          let rc ← sha256 slices 6 outPtr
          SolanaM.require (rc == 0) Errors.invalidAccount
          let eq ← pubkeyEq expectedKeyPtr outPtr
          SolanaM.require eq Err.invalidSeeds) := by
        refine stackWrites_bind_zero (stackWrites_rawStoreU64 _ _ hi (by simpa using hlt 0 8 (by omega))) (fun _ => ?_)
        refine stackWrites_bind_zero (stackWrites_rawStoreU8 _ _ hi (UInt64.lt_iff_toNat_lt.mpr (hlt 8 1 (by omega)))) (fun _ => ?_)
        refine stackWrites_bind_zero (writePdaMarker_stackWrites _ hi (hlt 9 21 (by omega))) (fun _ => ?_)
        refine stackWrites_bind_zero (writeShaSlice_stackWrites _ 0 _ _ hi (by simpa using hlt 64 16 (by omega))) (fun _ => ?_)
        refine stackWrites_bind_zero (writeShaSlice_stackWrites _ 1 _ _ hi (by simpa using hlt 64 32 (by omega))) (fun _ => ?_)
        refine stackWrites_bind_zero (writeShaSlice_stackWrites _ 2 _ _ hi (by simpa using hlt 64 48 (by omega))) (fun _ => ?_)
        refine stackWrites_bind_zero (writeShaSlice_stackWrites _ 3 _ _ hi (by simpa using hlt 64 64 (by omega))) (fun _ => ?_)
        refine stackWrites_bind_zero (writeShaSlice_stackWrites _ 4 _ _ hi (by simpa using hlt 64 80 (by omega))) (fun _ => ?_)
        refine stackWrites_bind_zero (writeShaSlice_stackWrites _ 5 _ _ hi (by simpa using hlt 64 96 (by omega))) (fun _ => ?_)
        refine stackWrites_bind_zero (stackWrites_sha256 _ _ _ hi (hlt 32 32 (by omega))) (fun _ => ?_)
        refine stackWrites_bind_zero (stackWrites_pureM (PureM.require _ _) 0 hi) (fun _ => ?_)
        refine stackWrites_bind_zero (stackWrites_pureM (PureM.pubkeyEq _ _) 0 hi) (fun _ => ?_)
        exact stackWrites_pureM (PureM.require _ _) 0 hi
      have h0' : s0.stackSp ≤ hi := UInt64.le_trans hsw0.2.1 hhi
      rcases hrest s0 _ s' (UInt64.le_iff_toNat_le.mpr (by simp)) h0' hok with ⟨hr1, hr2, hr3⟩
      exact ⟨UInt64.le_trans hsw0.1 (by simpa using hr1), UInt64.le_trans hr2 hsw0.2.1,
        fun addr haddr => (hr3 addr haddr).trans (hsw0.2.2 addr haddr)⟩

theorem multisigAcc_validateAndBumpOff_stackWrites (acc : AccountView) (progId hi : Ptr) :
    StackWrites 160 hi (MultisigAcc.validateAndBumpOff acc progId) := by
  intro s bumpOff s' hlo hhi hok
  unfold MultisigAcc.validateAndBumpOff at hok
  dsimp only [bind, SolanaM.bind] at hok
  cases h1 : pubkeyEq (AccountView.ownerPtr acc) progId s with
  | err e st => rw [h1] at hok; cases hok
  | ok owned s1 =>
      have hs1 : s1 = s := PureM.eq_state (PureM.pubkeyEq _ _) h1
      rw [hs1] at h1; rw [h1] at hok
      dsimp only [SolanaM.require] at hok
      by_cases hown : owned = true
      · simp only [hown, ↓reduceIte, SolanaM.pure, pure, AccountView.dataLen, LeanSVM.rawLoadU64,
          AccountView.readDataU64, AccountView.readDataU8, LeanSVM.rawLoadU8] at hok
        by_cases hdlen : 100 ≤ s.readU64 (acc + ABI.accDataLenOffset)
        · simp only [hdlen, decide_true, ↓reduceIte, SolanaM.pure, pure] at hok
          by_cases hdisc : (s.readU64 (acc + (ABI.accDataOffset + MultisigAcc.offDisc)) == Discriminators.accMultisig) = true
          · simp only [hdisc, ↓reduceIte, SolanaM.pure, pure] at hok
            by_cases htag : (s.readU8 (acc + (ABI.accDataOffset + MultisigAcc.offRentCollectorTag)) == 0) = true
            · simp only [htag, ↓reduceIte, SolanaM.pure, LeanSVM.rawLoadU32, SolanaM.bind] at hok
              by_cases hmem : (s.readU32 (acc.dataPtr + 95 + 1)).toUInt64 ≤
                  (s.readU64 (acc + ABI.accDataLenOffset) - (95 + 5)) / MultisigAcc.memberSize
              · simp only [hmem, decide_true, ↓reduceIte, SolanaM.pure, LeanSVM.rawLoadU8] at hok
                cases hv : Seeds.verifyMultisigPda (AccountView.keyPtr acc) (AccountView.dataPtr acc + MultisigAcc.offCreateKey)
                    progId (s.readU8 (AccountView.dataPtr acc + 95)) s with
                | err e st => rw [hv] at hok; cases hok
                | ok _ s2 =>
                    rw [hv] at hok; cases hok
                    exact verifyMultisigPda_stackWrites _ _ _ _ hi s () s' hlo hhi hv
              · simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at hok; cases hok
            · simp only [htag, Bool.false_eq_true, ↓reduceIte, SolanaM.pure, SolanaM.bind] at hok
              by_cases htag1 : (s.readU8 (acc + (ABI.accDataOffset + MultisigAcc.offRentCollectorTag)) == 1 &&
                  decide (132 ≤ s.readU64 (acc + ABI.accDataLenOffset))) = true
              · simp only [htag1, ↓reduceIte, SolanaM.pure, LeanSVM.rawLoadU32] at hok
                by_cases hmem : (s.readU32 (acc.dataPtr + 127 + 1)).toUInt64 ≤
                    (s.readU64 (acc + ABI.accDataLenOffset) - (127 + 5)) / MultisigAcc.memberSize
                · simp only [hmem, decide_true, ↓reduceIte, SolanaM.pure, LeanSVM.rawLoadU8] at hok
                  cases hv : Seeds.verifyMultisigPda (AccountView.keyPtr acc) (AccountView.dataPtr acc + MultisigAcc.offCreateKey)
                      progId (s.readU8 (AccountView.dataPtr acc + 127)) s with
                  | err e st => rw [hv] at hok; cases hok
                  | ok _ s2 =>
                      rw [hv] at hok; cases hok
                      exact verifyMultisigPda_stackWrites _ _ _ _ hi s () s' hlo hhi hv
                · simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at hok; cases hok
              · simp only [htag1, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at hok; cases hok
          · simp only [hdisc, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at hok; cases hok
        · simp only [hdlen, decide_false, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at hok; cases hok
      · simp only [hown, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at hok; cases hok

theorem verifySpendingLimitPda_stackWrites
    (expectedKeyPtr multisigKeyPtr createKeyPtr progIdPtr : Ptr) (bump : UInt8) (hi : UInt64) :
    StackWrites 192 hi (Effects.SpendingLimit.verifySpendingLimitPda expectedKeyPtr multisigKeyPtr createKeyPtr progIdPtr bump) := by
  intro s _ s' hlo hhi hok
  unfold Effects.SpendingLimit.verifySpendingLimitPda at hok
  dsimp only [bind, SolanaM.bind] at hok
  cases h0 : stackAlloc 192 s with
  | err e st => rw [h0] at hok; cases hok
  | ok buf s0 =>
      have h192 : (192 : UInt64) = (192 + 7) &&& 0xFFFFFFFFFFFFFFF8 := rfl
      have hbuf_eq : buf = s.stackSp - 192 := by
        have := ((stackAlloc_ok_iff 192 buf s s0).mp h0).1
        rw [← h192] at this; exact this
      have hsw0 : s.stackSp - 192 ≤ s0.stackSp ∧ s0.stackSp ≤ s.stackSp ∧ ∀ addr, hi ≤ addr → s0.mem addr = s.mem addr := by
        rcases (stackAlloc_ok_iff 192 buf s s0).mp h0 with ⟨hbuf, hs0⟩
        subst hs0
        rw [hbuf_eq]
        exact ⟨UInt64.le_refl _, UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_sub_of_le _ _ hlo]; omega), fun _ _ => rfl⟩
      rw [h0] at hok; dsimp only at hok
      have hbuf_hi : buf.toNat + 192 ≤ hi.toNat := by
        have hloN := UInt64.le_iff_toNat_le.mp hlo
        have hhiN := UInt64.le_iff_toNat_le.mp hhi
        have h192N : (192 : UInt64).toNat = 192 := rfl
        rw [hbuf_eq, UInt64.toNat_sub_of_le _ _ hlo, h192N]
        omega
      have hsz : hi.toNat < 2 ^ 64 := hi.toBitVec.isLt
      have hlt (k w : Nat) (hk : k + w ≤ 192) : (buf + UInt64.ofNat k).toNat + w ≤ hi.toNat := by
        have : (UInt64.ofNat k).toNat = k := Nat.mod_eq_of_lt (by omega)
        rw [UInt64.toNat_add, this, Nat.mod_eq_of_lt (by omega)]
        omega
      have hrest : StackWrites 0 hi (do
          rawStoreU64 buf Seeds.tagMultisig
          rawStoreU64 (buf + 8) Effects.SpendingLimit.tagSpendingLimit0
          rawStoreU32 (buf + 16) Effects.SpendingLimit.tagSpendingLimit1
          rawStoreU16 (buf + 20) Effects.SpendingLimit.tagSpendingLimit2
          rawStoreU8 (buf + 22) bump
          Seeds.writePdaMarker (buf + 23)
          let outPtr := buf + 48
          let slices := buf + 80
          Seeds.writeShaSlice slices 0 buf 8
          Seeds.writeShaSlice slices 1 multisigKeyPtr 32
          Seeds.writeShaSlice slices 2 (buf + 8) 14
          Seeds.writeShaSlice slices 3 createKeyPtr 32
          Seeds.writeShaSlice slices 4 (buf + 22) 1
          Seeds.writeShaSlice slices 5 progIdPtr 32
          Seeds.writeShaSlice slices 6 (buf + 23) 21
          let rc ← sha256 slices 7 outPtr
          SolanaM.require (rc == 0) Errors.invalidAccount
          let eq ← pubkeyEq expectedKeyPtr outPtr
          SolanaM.require eq Err.invalidSeeds) := by
        refine stackWrites_bind_zero (stackWrites_rawStoreU64 _ _ hi (by simpa using hlt 0 8 (by omega))) (fun _ => ?_)
        refine stackWrites_bind_zero (stackWrites_rawStoreU64 _ _ hi (hlt 8 8 (by omega))) (fun _ => ?_)
        refine stackWrites_bind_zero (stackWrites_rawStoreU32 _ _ hi (hlt 16 4 (by omega))) (fun _ => ?_)
        refine stackWrites_bind_zero (stackWrites_rawStoreU16 _ _ hi (hlt 20 2 (by omega))) (fun _ => ?_)
        refine stackWrites_bind_zero (stackWrites_rawStoreU8 _ _ hi (UInt64.lt_iff_toNat_lt.mpr (hlt 22 1 (by omega)))) (fun _ => ?_)
        refine stackWrites_bind_zero (writePdaMarker_stackWrites _ hi (hlt 23 21 (by omega))) (fun _ => ?_)
        refine stackWrites_bind_zero (writeShaSlice_stackWrites _ 0 _ _ hi (by simpa using hlt 80 16 (by omega))) (fun _ => ?_)
        refine stackWrites_bind_zero (writeShaSlice_stackWrites _ 1 _ _ hi (by simpa using hlt 80 32 (by omega))) (fun _ => ?_)
        refine stackWrites_bind_zero (writeShaSlice_stackWrites _ 2 _ _ hi (by simpa using hlt 80 48 (by omega))) (fun _ => ?_)
        refine stackWrites_bind_zero (writeShaSlice_stackWrites _ 3 _ _ hi (by simpa using hlt 80 64 (by omega))) (fun _ => ?_)
        refine stackWrites_bind_zero (writeShaSlice_stackWrites _ 4 _ _ hi (by simpa using hlt 80 80 (by omega))) (fun _ => ?_)
        refine stackWrites_bind_zero (writeShaSlice_stackWrites _ 5 _ _ hi (by simpa using hlt 80 96 (by omega))) (fun _ => ?_)
        refine stackWrites_bind_zero (writeShaSlice_stackWrites _ 6 _ _ hi (by simpa using hlt 80 112 (by omega))) (fun _ => ?_)
        refine stackWrites_bind_zero (stackWrites_sha256 _ _ _ hi (hlt 48 32 (by omega))) (fun _ => ?_)
        refine stackWrites_bind_zero (stackWrites_pureM (PureM.require _ _) 0 hi) (fun _ => ?_)
        refine stackWrites_bind_zero (stackWrites_pureM (PureM.pubkeyEq _ _) 0 hi) (fun _ => ?_)
        exact stackWrites_pureM (PureM.require _ _) 0 hi
      have h0' : s0.stackSp ≤ hi := UInt64.le_trans hsw0.2.1 hhi
      rcases hrest s0 _ s' (UInt64.le_iff_toNat_le.mpr (by simp)) h0' hok with ⟨hr1, hr2, hr3⟩
      exact ⟨UInt64.le_trans hsw0.1 (by simpa using hr1), UInt64.le_trans hr2 hsw0.2.1,
        fun addr haddr => (hr3 addr haddr).trans (hsw0.2.2 addr haddr)⟩

theorem validateSpendingLimitFor_stackWrites_and_acc
    (slAcc multisig : AccountView) (progId hi : Ptr)
    (sl : Effects.SpendingLimit.SpendingLimitFor) (s s' : SvmState)
    (hlo : 192 ≤ s.stackSp) (hhi : s.stackSp ≤ hi)
    (h : Effects.SpendingLimit.validateSpendingLimitFor slAcc multisig progId s = .ok sl s') :
    sl.slAcc = slAcc ∧ sl.multisig = multisig ∧
    (∀ addr, hi ≤ addr → s'.mem addr = s.mem addr) := by
  unfold Effects.SpendingLimit.validateSpendingLimitFor at h
  dsimp only [bind, SolanaM.bind] at h
  cases ho : pubkeyEq (AccountView.ownerPtr slAcc) progId s with
  | err e st => rw [ho] at h; cases h
  | ok bOwn s1 =>
      have hs1 : s1 = s := PureM.eq_state (PureM.pubkeyEq _ _) ho
      rw [hs1] at ho; rw [ho] at h; dsimp only [SolanaM.require] at h
      by_cases hbOwn : bOwn = true
      · simp only [hbOwn, ↓reduceIte, SolanaM.pure, pure, AccountView.dataLen, LeanSVM.rawLoadU64,
          AccountView.readDataU64] at h
        by_cases hlen : Effects.SpendingLimit.SpendingAcc.offMembers + 4 ≤ s.readU64 (slAcc + ABI.accDataLenOffset)
        · simp only [hlen, decide_true, ↓reduceIte, SolanaM.pure] at h
          by_cases hdisc :
              (s.readU64 (slAcc + (ABI.accDataOffset + Effects.SpendingLimit.SpendingAcc.offDisc)) ==
                  Discriminators.accSpendingLimit) = true
          · simp only [hdisc, ↓reduceIte, SolanaM.pure] at h
            cases hm : pubkeyEq (AccountView.dataPtr slAcc + Effects.SpendingLimit.SpendingAcc.offMultisig)
                (AccountView.keyPtr multisig) s with
            | err e st => rw [hm] at h; cases h
            | ok bMs s2 =>
                have hs2 : s2 = s := PureM.eq_state (PureM.pubkeyEq _ _) hm
                rw [hs2] at hm; rw [hm] at h; dsimp only at h
                by_cases hbMs : bMs = true
                · simp only [hbMs, ↓reduceIte, SolanaM.pure, LeanSVM.rawLoadU8] at h
                  cases hv : Effects.SpendingLimit.verifySpendingLimitPda (AccountView.keyPtr slAcc)
                      (AccountView.keyPtr multisig) (AccountView.dataPtr slAcc + Effects.SpendingLimit.SpendingAcc.offCreateKey)
                      progId (s.readU8 (AccountView.dataPtr slAcc + Effects.SpendingLimit.SpendingAcc.offBump)) s with
                  | err e st => rw [hv] at h; cases h
                  | ok _ s3 =>
                      rw [hv] at h; cases h
                      have hsw := verifySpendingLimitPda_stackWrites _ _ _ _ _ hi s () s' hlo hhi hv
                      exact ⟨rfl, rfl, hsw.2.2⟩
                · simp only [hbMs, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h; cases h
          · simp only [hdisc, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h; cases h
        · simp only [hlen, decide_false, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h; cases h
      · simp only [hbOwn, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h; cases h

private theorem readU64_eq_of_mem_above (m1 m2 : SvmState) (stackHi p : Ptr)
    (hm : ∀ a, stackHi ≤ a → m1.mem a = m2.mem a)
    (hp : stackHi ≤ p) (hnw : p.toNat + 8 ≤ 2 ^ 64) :
    m1.readU64 p = m2.readU64 p := by
  have hb (k : UInt64) (hk : k.toNat < 8) : m1.mem (p + k) = m2.mem (p + k) := by
    apply hm
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have := UInt64.le_iff_toNat_le.mp hp
    omega
  simp only [SvmState.readU64, SvmState.readU32]
  have h0 : m1.mem p = m2.mem p := by simpa using hb 0 (by decide)
  have h1 := hb 1 (by decide)
  have h2 := hb 2 (by decide)
  have h3 := hb 3 (by decide)
  have h4 := hb 4 (by decide)
  have h5 := hb 5 (by decide)
  have h6 := hb 6 (by decide)
  have h7 := hb 7 (by decide)
  have h41 : p + 4 + 1 = p + 5 := by bv_decide
  have h42 : p + 4 + 2 = p + 6 := by bv_decide
  have h43 : p + 4 + 3 = p + 7 := by bv_decide
  rw [h0, h1, h2, h3, h4, h41, h5, h42, h6, h43, h7]

private theorem readPubkey_eq_of_mem_above (m1 m2 : SvmState) (stackHi p : Ptr)
    (hm : ∀ a, stackHi ≤ a → m1.mem a = m2.mem a)
    (hp : stackHi ≤ p) (hnw : p.toNat + 32 ≤ 2 ^ 64) :
    readPubkey m1 p = readPubkey m2 p := by
  have hle (k : UInt64) (hk : k.toNat ≤ 24) : stackHi ≤ p + k := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have := UInt64.le_iff_toNat_le.mp hp; omega
  have hnw' (k : UInt64) (hk : k.toNat ≤ 24) : (p + k).toNat + 8 ≤ 2 ^ 64 := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
  unfold readPubkey
  rw [readU64_eq_of_mem_above m1 m2 stackHi p hm hp (by omega),
      readU64_eq_of_mem_above m1 m2 stackHi (p + 8) hm (hle 8 (by decide)) (hnw' 8 (by decide)),
      readU64_eq_of_mem_above m1 m2 stackHi (p + 16) hm (hle 16 (by decide)) (hnw' 16 (by decide)),
      readU64_eq_of_mem_above m1 m2 stackHi (p + 24) hm (hle 24 (by decide)) (hnw' 24 (by decide))]

/-- Handler-level close-guard theorem for `SpendingLimitIx.multisigRemoveSpendingLimit`:
    any successful call proves `configAuth` signed, `slAcc` is owned by `progId`,
    carries `accSpendingLimit`, belongs to `multisig`, and is distinct and writable
    from `rentCollector`. -/
theorem multisigRemoveSpendingLimit_requires_valid_sl
    (a0 : AccountView) (progId stackHi : Ptr) (s s' : SvmState)
    (hlo : 352 ≤ s.stackSp) (hhi : s.stackSp ≤ stackHi)
    (hAccHi : ∀ configAuth slAcc rentCollectorRaw rentCollector,
      AccountView.nextCursor a0 s = .ok configAuth s →
      AccountView.nextCursor configAuth s = .ok slAcc s →
      AccountView.nextCursor slAcc s = .ok rentCollectorRaw s →
      AccountView.resolveDup rentCollectorRaw 1 configAuth Err.invalidAccountData s = .ok rentCollector s →
      stackHi ≤ a0 ∧ stackHi ≤ slAcc ∧ stackHi ≤ rentCollector ∧ stackHi ≤ progId ∧
      a0.toNat + 256 ≤ 2 ^ 64 ∧ slAcc.toNat + 256 ≤ 2 ^ 64 ∧
      rentCollector.toNat + 256 ≤ 2 ^ 64 ∧ progId.toNat + 32 ≤ 2 ^ 64)
    (h : SpendingLimitIx.multisigRemoveSpendingLimit a0 progId s = .ok () s') :
    ∃ configAuth slAcc rentCollectorRaw rentCollector,
      AccountView.nextCursor a0 s = .ok configAuth s ∧
      AccountView.nextCursor configAuth s = .ok slAcc s ∧
      AccountView.nextCursor slAcc s = .ok rentCollectorRaw s ∧
      AccountView.resolveDup rentCollectorRaw 1 configAuth Err.invalidAccountData s = .ok rentCollector s ∧
      s.readU8 (configAuth + ABI.accIsSignerOffset) ≠ 0 ∧
      s.readU8 (slAcc + ABI.accIsWritableOffset) ≠ 0 ∧
      s.readU8 (rentCollector + ABI.accIsWritableOffset) ≠ 0 ∧
      readPubkey s (slAcc + ABI.accOwnerOffset) = readPubkey s progId ∧
      s.readU64 (AccountView.dataPtr slAcc + Effects.SpendingLimit.SpendingAcc.offDisc) =
        Discriminators.accSpendingLimit ∧
      readPubkey s (AccountView.dataPtr slAcc + Effects.SpendingLimit.SpendingAcc.offMultisig) =
        readPubkey s (a0 + ABI.accKeyOffset) ∧
      readPubkey s (slAcc + ABI.accKeyOffset) ≠ readPubkey s (rentCollector + ABI.accKeyOffset) := by
  unfold SpendingLimitIx.multisigRemoveSpendingLimit at h
  dsimp only [bind, SolanaM.bind] at h
  cases h1 : AccountView.nextCursor a0 s with
  | err e st => rw [h1] at h; cases h
  | ok configAuth s1 =>
      have hs1 : s1 = s := PureM.eq_state (PureM.nextCursor _) h1
      rw [hs1] at h1; rw [h1] at h; dsimp only at h
      cases h2 : AccountView.nextCursor configAuth s with
      | err e st => rw [h2] at h; cases h
      | ok slAcc s2 =>
          have hs2 : s2 = s := PureM.eq_state (PureM.nextCursor _) h2
          rw [hs2] at h2; rw [h2] at h; dsimp only at h
          cases h3 : AccountView.nextCursor slAcc s with
          | err e st => rw [h3] at h; cases h
          | ok rentCollectorRaw s3 =>
              have hs3 : s3 = s := PureM.eq_state (PureM.nextCursor _) h3
              rw [hs3] at h3; rw [h3] at h; dsimp only at h
              have hpRes : PureM (AccountView.resolveDup rentCollectorRaw 1 configAuth) := by
                unfold AccountView.resolveDup
                exact PureM.bind (PureM.rawLoadU8 _) (fun d =>
                  PureM.ite (d == ABI.nonDupMarker) (fun _ => PureM.pure _) (fun _ =>
                    PureM.bind (PureM.require _ _) (fun _ => PureM.pure _)))
              cases h4 : AccountView.resolveDup rentCollectorRaw 1 configAuth Err.invalidAccountData s with
              | err e st => rw [h4] at h; cases h
              | ok rentCollector s4 =>
                  have hs4 : s4 = s := PureM.eq_state hpRes h4
                  rw [hs4] at h4; rw [h4] at h; dsimp only at h
                  rcases hAccHi configAuth slAcc rentCollectorRaw rentCollector h1 h2 h3 h4 with
                    ⟨ha0Hi, hslHi, hrcHi, hprogHi, ha0NW, hslNW, hrcNW, hprogNW⟩
                  cases hnd0 : (AccountView.requireNonDup a0) s with
                  | err e st => rw [hnd0] at h; cases h
                  | ok _ s5 =>
                      have hs5 : s5 = s := PureM.eq_state (PureM.requireNonDup _) hnd0
                      rw [hs5] at hnd0; rw [hnd0] at h; dsimp only at h
                      cases hsig : (AccountView.requireSigner configAuth) s with
                      | err e st => rw [hsig] at h; cases h
                      | ok _ s6 =>
                          have hs6 : s6 = s := PureM.eq_state (PureM.requireSigner _) hsig
                          rw [hs6] at hsig; rw [hsig] at h; dsimp only at h
                          cases hnd1 : (AccountView.requireNonDup slAcc) s with
                          | err e st => rw [hnd1] at h; cases h
                          | ok _ s7 =>
                              have hs7 : s7 = s := PureM.eq_state (PureM.requireNonDup _) hnd1
                              rw [hs7] at hnd1; rw [hnd1] at h; dsimp only at h
                              cases hwr1 : (AccountView.requireWritable slAcc) s with
                              | err e st => rw [hwr1] at h; cases h
                              | ok _ s8 =>
                                  have hs8 : s8 = s := PureM.eq_state (PureM.requireWritable _) hwr1
                                  rw [hs8] at hwr1; rw [hwr1] at h; dsimp only at h
                                  cases hwr2 : (AccountView.requireWritable rentCollector) s with
                                  | err e st => rw [hwr2] at h; cases h
                                  | ok _ s9 =>
                                      have hs9 : s9 = s := PureM.eq_state (PureM.requireWritable _) hwr2
                                      rw [hs9] at hwr2; rw [hwr2] at h; dsimp only at h
                                      cases hms : MultisigAcc.validateAndBumpOff a0 progId s with
                                      | err e st => rw [hms] at h; cases h
                                      | ok _ s10 =>
                                          rw [hms] at h; dsimp only at h
                                          have hlo160 : 160 ≤ s.stackSp := UInt64.le_trans (by decide) hlo
                                          have hsw := multisigAcc_validateAndBumpOff_stackWrites a0 progId stackHi s _ s10 hlo160 hhi hms
                                          have hs10_lo : 192 ≤ s10.stackSp := by
                                            rw [UInt64.le_iff_toNat_le]
                                            have hloN := UInt64.le_iff_toNat_le.mp hlo
                                            have hs10N := UInt64.le_iff_toNat_le.mp hsw.1
                                            rw [UInt64.toNat_sub_of_le _ _ hlo160] at hs10N
                                            have : (352 : UInt64).toNat = 352 := rfl
                                            have : (160 : UInt64).toNat = 160 := rfl
                                            have : (192 : UInt64).toNat = 192 := rfl
                                            omega
                                          have hs10_hi : s10.stackSp ≤ stackHi := UInt64.le_trans hsw.2.1 hhi
                                          cases hau : pubkeyEq (AccountView.dataPtr a0 + MultisigAcc.offConfigAuthority)
                                              (AccountView.keyPtr configAuth) s10 with
                                          | err e st => rw [hau] at h; cases h
                                          | ok authEq s11 =>
                                              have hs11 : s11 = s10 := PureM.eq_state (PureM.pubkeyEq _ _) hau
                                              rw [hs11] at hau; rw [hau] at h; dsimp only [SolanaM.require] at h
                                              by_cases hauth : authEq = true
                                              · simp only [hauth, ↓reduceIte, SolanaM.pure] at h
                                                cases hsl : Effects.SpendingLimit.validateSpendingLimitFor slAcc a0 progId s10 with
                                                | err e st => rw [hsl] at h; cases h
                                                | ok sl s12 =>
                                                    rw [hsl] at h; dsimp only at h
                                                    have hslSpec := spendingLimitFor_requires_owner_disc_multisig slAcc a0 progId sl s10 s12 hsl
                                                    have hslAcc := validateSpendingLimitFor_stackWrites_and_acc slAcc a0 progId stackHi sl s10 s12 hs10_lo hs10_hi hsl
                                                    cases hcl : Effects.SpendingLimit.closeSpendingLimit sl rentCollector s12 with
                                                    | err e st => rw [hcl] at h; cases h
                                                    | ok _ s13 =>
                                                        unfold Effects.SpendingLimit.closeSpendingLimit at hcl
                                                        dsimp only [bind, SolanaM.bind] at hcl
                                                        cases hc1 : (AccountView.requireWritable sl.slAcc) s12 with
                                                        | err e st => rw [hc1] at hcl; cases hcl
                                                        | ok _ s12a =>
                                                            have hs12a : s12a = s12 := PureM.eq_state (PureM.requireWritable _) hc1
                                                            rw [hs12a] at hc1; rw [hc1] at hcl; dsimp only at hcl
                                                            cases hc2 : (AccountView.requireWritable rentCollector) s12 with
                                                            | err e st => rw [hc2] at hcl; cases hcl
                                                            | ok _ s12b =>
                                                                have hs12b : s12b = s12 := PureM.eq_state (PureM.requireWritable _) hc2
                                                                rw [hs12b] at hc2; rw [hc2] at hcl; dsimp only at hcl
                                                                have hclose := closeAccount_requires_writable_non_aliased sl.slAcc rentCollector s12 s13 hcl
                                                                have hsig_val : s.readU8 (configAuth + ABI.accIsSignerOffset) ≠ 0 := by
                                                                  unfold AccountView.requireSigner AccountView.isSigner LeanSVM.rawLoadU8 SolanaM.require at hsig
                                                                  dsimp only [bind, SolanaM.bind, pure, SolanaM.pure] at hsig
                                                                  split at hsig <;> simp_all
                                                                have hwr1_val : s.readU8 (slAcc + ABI.accIsWritableOffset) ≠ 0 := by
                                                                  unfold AccountView.requireWritable AccountView.isWritable LeanSVM.rawLoadU8 SolanaM.require at hwr1
                                                                  dsimp only [bind, SolanaM.bind, pure, SolanaM.pure] at hwr1
                                                                  split at hwr1 <;> simp_all
                                                                have hwr2_val : s.readU8 (rentCollector + ABI.accIsWritableOffset) ≠ 0 := by
                                                                  unfold AccountView.requireWritable AccountView.isWritable LeanSVM.rawLoadU8 SolanaM.require at hwr2
                                                                  dsimp only [bind, SolanaM.bind, pure, SolanaM.pure] at hwr2
                                                                  split at hwr2 <;> simp_all
                                                                have hmem_s10 (a : UInt64) (ha : stackHi ≤ a) : s10.mem a = s.mem a :=
                                                                  hsw.2.2 a ha
                                                                have hmem_s12 (a : UInt64) (ha : stackHi ≤ a) : s12.mem a = s.mem a :=
                                                                  (hslAcc.2.2 a ha).trans (hmem_s10 a ha)
                                                                have hle_off (p off : Ptr) (hp : stackHi ≤ p) (hpnw : p.toNat + 256 ≤ 2 ^ 64)
                                                                    (hoff : off.toNat ≤ 200) : stackHi ≤ p + off := by
                                                                  rw [UInt64.le_iff_toNat_le, UInt64.toNat_add,
                                                                    Nat.mod_eq_of_lt (by omega)]
                                                                  have := UInt64.le_iff_toNat_le.mp hp; omega
                                                                have hnw_off (p off : Ptr) (hpnw : p.toNat + 256 ≤ 2 ^ 64)
                                                                    (hoff : off.toNat ≤ 200) : (p + off).toNat + 32 ≤ 2 ^ 64 := by
                                                                  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
                                                                refine ⟨configAuth, slAcc, rentCollectorRaw, rentCollector,
                                                                  ?_, ?_, ?_, ?_, hsig_val, hwr1_val, hwr2_val, ?_, ?_, ?_, ?_⟩
                                                                · simp [hs1]
                                                                · simp [h2]
                                                                · simp [h3]
                                                                · simp [h4]
                                                                · rw [← readPubkey_eq_of_mem_above s10 s stackHi (slAcc + ABI.accOwnerOffset)
                                                                      hmem_s10 (hle_off slAcc _ hslHi hslNW (by decide))
                                                                      (hnw_off slAcc _ hslNW (by decide)),
                                                                    ← readPubkey_eq_of_mem_above s10 s stackHi progId hmem_s10 hprogHi hprogNW]
                                                                  exact hslSpec.1
                                                                · have hdp : stackHi ≤ AccountView.dataPtr slAcc + Effects.SpendingLimit.SpendingAcc.offDisc := by
                                                                    simpa [AccountView.dataPtr, UInt64.add_assoc] using
                                                                      hle_off slAcc (ABI.accDataOffset + Effects.SpendingLimit.SpendingAcc.offDisc) hslHi hslNW (by decide)
                                                                  have hdpnw : (AccountView.dataPtr slAcc + Effects.SpendingLimit.SpendingAcc.offDisc).toNat + 8 ≤ 2 ^ 64 := by
                                                                    have h32 := hnw_off slAcc (ABI.accDataOffset + Effects.SpendingLimit.SpendingAcc.offDisc) hslNW (by decide)
                                                                    simpa [AccountView.dataPtr, UInt64.add_assoc] using
                                                                      Nat.le_trans (Nat.add_le_add_left (by decide : 8 ≤ 32) _) h32
                                                                  rw [← readU64_eq_of_mem_above s10 s stackHi _ hmem_s10 hdp hdpnw]
                                                                  exact hslSpec.2.1
                                                                · rw [← readPubkey_eq_of_mem_above s10 s stackHi (AccountView.dataPtr slAcc + Effects.SpendingLimit.SpendingAcc.offMultisig)
                                                                      hmem_s10
                                                                      (by simpa [AccountView.dataPtr, UInt64.add_assoc] using
                                                                        hle_off slAcc (ABI.accDataOffset + Effects.SpendingLimit.SpendingAcc.offMultisig) hslHi hslNW (by decide))
                                                                      (by simpa [AccountView.dataPtr, UInt64.add_assoc] using
                                                                        hnw_off slAcc (ABI.accDataOffset + Effects.SpendingLimit.SpendingAcc.offMultisig) hslNW (by decide)),
                                                                    ← readPubkey_eq_of_mem_above s10 s stackHi (a0 + ABI.accKeyOffset)
                                                                      hmem_s10
                                                                      (hle_off a0 ABI.accKeyOffset ha0Hi ha0NW (by decide))
                                                                      (hnw_off a0 ABI.accKeyOffset ha0NW (by decide))]
                                                                  exact hslSpec.2.2
                                                                · intro heq
                                                                  apply hclose.2.2
                                                                  rw [hslAcc.1,
                                                                    readPubkey_eq_of_mem_above s12 s stackHi (slAcc + ABI.accKeyOffset)
                                                                      hmem_s12
                                                                      (hle_off slAcc _ hslHi hslNW (by decide))
                                                                      (hnw_off slAcc _ hslNW (by decide)),
                                                                    readPubkey_eq_of_mem_above s12 s stackHi (rentCollector + ABI.accKeyOffset)
                                                                      hmem_s12
                                                                      (hle_off rentCollector _ hrcHi hrcNW (by decide))
                                                                      (hnw_off rentCollector _ hrcNW (by decide))]
                                                                  exact heq
                                              · simp only [hauth, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h; cases h

private theorem isZero32_true_implies_zero (p : Ptr) (s : SvmState)
    (h : Helpers.isZero32 p s = .ok true s) :
    readPubkey s p = LeanSVM.Verify.Pubkey.zero := by
  unfold Helpers.isZero32 at h
  dsimp only [bind, SolanaM.bind, pure, SolanaM.pure, LeanSVM.rawLoadU64] at h
  injection h with heq
  have heq' : (s.readU64 p ||| s.readU64 (p + 8) ||| s.readU64 (p + 16) ||| s.readU64 (p + 24)) = 0 :=
    beq_iff_eq.mp heq
  have hw : s.readU64 p = 0 ∧ s.readU64 (p + 8) = 0 ∧ s.readU64 (p + 16) = 0 ∧ s.readU64 (p + 24) = 0 := by
    bv_decide
  unfold readPubkey LeanSVM.Verify.Pubkey.zero
  rw [hw.1, hw.2.1, hw.2.2.1, hw.2.2.2]

/-- `Effects.Init.allocateAndAssignPda` only succeeds if `pdaAcc` is uninitialized
    (`dataLen = 0` and System-owned) and `sysProg` is the executable System Program in the pre-state `s`. -/
theorem allocateAndAssignPda_requires_uninit_prestate
    (sysProg payer pdaAcc : AccountView) (progId space signersArrPtr : UInt64)
    (s s' : SvmState)
    (h : Effects.Init.allocateAndAssignPda sysProg payer pdaAcc progId space signersArrPtr s = .ok () s') :
    s.readU64 (pdaAcc + ABI.accDataLenOffset) = 0 ∧
    readPubkey s (pdaAcc + ABI.accOwnerOffset) = LeanSVM.Verify.Pubkey.zero ∧
    readPubkey s (sysProg + ABI.accKeyOffset) = LeanSVM.Verify.Pubkey.zero ∧
    s.readU8 (sysProg + ABI.accIsExecutableOffset) ≠ 0 := by
  unfold Effects.Init.allocateAndAssignPda at h
  dsimp only [bind, SolanaM.bind] at h
  cases hf : Effects.Init.validateFreshPda sysProg pdaAcc s with
  | err e st => rw [hf] at h; cases h
  | ok fresh s1 =>
      have hfresh := freshPda_requires_empty sysProg pdaAcc fresh s s1 hf
      have hs1 : s1 = s := hfresh.1
      have hlen0 : s.readU64 (pdaAcc + ABI.accDataLenOffset) = 0 := hfresh.2
      unfold Effects.Init.validateFreshPda at hf
      dsimp only [bind, SolanaM.bind] at hf
      cases hr : requireSystemProgram sysProg s with
      | err e st => rw [hr] at hf; cases hf
      | ok _ s0 =>
          have hs0 : s0 = s := by
            unfold requireSystemProgram at hr
            dsimp only [bind, SolanaM.bind] at hr
            cases hz : Helpers.isZero32 (AccountView.keyPtr sysProg) s with
            | err e st => rw [hz] at hr; cases hr
            | ok b sb =>
                have hsb := PureM.eq_state (isZero32_pure _) hz
                rw [hsb] at hz; rw [hz] at hr; dsimp only [SolanaM.require] at hr
                by_cases hb : b = true
                · simp only [hb, ↓reduceIte, SolanaM.pure, pure, AccountView.isExecutable,
                    LeanSVM.rawLoadU8, bind, SolanaM.bind] at hr
                  split at hr <;> cases hr <;> rfl
                · simp only [hb, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at hr; cases hr
          rw [hs0] at hr; rw [hr] at hf
          dsimp only [AccountView.dataLen, LeanSVM.rawLoadU64, SolanaM.require, SolanaM.pure, pure] at hf
          have hlen_b : (s.readU64 (pdaAcc + ABI.accDataLenOffset) == 0) = true := beq_iff_eq.mpr hlen0
          rw [hlen_b] at hf; simp only [↓reduceIte, SolanaM.pure] at hf
          cases hz2 : Helpers.isZero32 (AccountView.ownerPtr pdaAcc) s with
          | err e st => rw [hz2] at hf; cases hf
          | ok b2 s2 =>
              have hs2 := PureM.eq_state (isZero32_pure _) hz2
              rw [hs2] at hz2; rw [hz2] at hf
              by_cases hb2 : b2 = true
              · subst hb2
                have hown0 : readPubkey s (pdaAcc + ABI.accOwnerOffset) = LeanSVM.Verify.Pubkey.zero :=
                  isZero32_true_implies_zero (AccountView.ownerPtr pdaAcc) s hz2
                unfold requireSystemProgram at hr
                dsimp only [bind, SolanaM.bind] at hr
                cases hz1 : Helpers.isZero32 (AccountView.keyPtr sysProg) s with
                | err e st => rw [hz1] at hr; cases hr
                | ok b1 sb =>
                    have hsb := PureM.eq_state (isZero32_pure _) hz1
                    rw [hsb] at hz1; rw [hz1] at hr; dsimp only [SolanaM.require] at hr
                    by_cases hb1 : b1 = true
                    · subst hb1
                      simp only [↓reduceIte, SolanaM.pure, pure, AccountView.isExecutable,
                        LeanSVM.rawLoadU8, bind, SolanaM.bind] at hr
                      by_cases hex : (s.readU8 (sysProg + ABI.accIsExecutableOffset) != 0) = true
                      · have hsys0 : readPubkey s (sysProg + ABI.accKeyOffset) = LeanSVM.Verify.Pubkey.zero :=
                          isZero32_true_implies_zero (AccountView.keyPtr sysProg) s hz1
                        exact ⟨hlen0, hown0, hsys0, by simpa using hex⟩
                      · simp only [hex, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at hr; cases hr
                    · simp only [hb1, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at hr; cases hr
              · simp only [hb2, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at hf; cases hf

/-- Handler-level creation pre-state theorem for `ConfigIx.multisigCreateV2` (`enforceFee := false`):
    any successful call requires `multisig` to be non-dup and writable, `createKey` and `creator` to be
    signers (`creator` writable) in the pre-state `s`, and `multisig` to be uninitialized (`dataLen = 0`
    and System-owned) immediately before PDA initialization. -/
theorem multisigCreateV2_requires_uninit
    (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) (s s' : SvmState)
    (h : ConfigIx.multisigCreateV2 a0 progId ixPtr ixLen (enforceFee := false) s = .ok () s') :
    ∃ treasury multisig createKey creator sysProg,
      AccountView.nextCursor a0 s = .ok treasury s ∧
      AccountView.nextCursor treasury s = .ok multisig s ∧
      AccountView.nextCursor multisig s = .ok createKey s ∧
      AccountView.nextCursor createKey s = .ok creator s ∧
      AccountView.nextCursor creator s = .ok sysProg s ∧
      s.readU8 multisig = ABI.nonDupMarker ∧
      s.readU8 (multisig + ABI.accIsWritableOffset) ≠ 0 ∧
      s.readU8 (createKey + ABI.accIsSignerOffset) ≠ 0 ∧
      s.readU8 (creator + ABI.accIsSignerOffset) ≠ 0 ∧
      s.readU8 (creator + ABI.accIsWritableOffset) ≠ 0 ∧
      ∃ sPreInit,
        sPreInit.readU64 (multisig + ABI.accDataLenOffset) = 0 ∧
        readPubkey sPreInit (multisig + ABI.accOwnerOffset) = LeanSVM.Verify.Pubkey.zero := by
  unfold ConfigIx.multisigCreateV2 at h
  dsimp only [bind, SolanaM.bind] at h
  cases h1 : AccountView.nextCursor a0 s with
  | err e st => rw [h1] at h; cases h
  | ok treasury s1 =>
      have hs1 : s1 = s := PureM.eq_state (PureM.nextCursor _) h1
      rw [hs1] at h1; rw [h1] at h; dsimp only at h
      cases h2 : AccountView.nextCursor treasury s with
      | err e st => rw [h2] at h; cases h
      | ok multisig s2 =>
          have hs2 : s2 = s := PureM.eq_state (PureM.nextCursor _) h2
          rw [hs2] at h2; rw [h2] at h; dsimp only at h
          cases h3 : AccountView.nextCursor multisig s with
          | err e st => rw [h3] at h; cases h
          | ok createKey s3 =>
              have hs3 : s3 = s := PureM.eq_state (PureM.nextCursor _) h3
              rw [hs3] at h3; rw [h3] at h; dsimp only at h
              cases h4 : AccountView.nextCursor createKey s with
              | err e st => rw [h4] at h; cases h
              | ok creator s4 =>
                  have hs4 : s4 = s := PureM.eq_state (PureM.nextCursor _) h4
                  rw [hs4] at h4; rw [h4] at h; dsimp only at h
                  cases h5 : AccountView.nextCursor creator s with
                  | err e st => rw [h5] at h; cases h
                  | ok sysProg s5 =>
                      have hs5 : s5 = s := PureM.eq_state (PureM.nextCursor _) h5
                      rw [hs5] at h5; rw [h5] at h; dsimp only at h
                      cases hnd : (AccountView.requireNonDup multisig) s with
                      | err e st => rw [hnd] at h; cases h
                      | ok _ s6 =>
                          have hs6 : s6 = s := PureM.eq_state (PureM.requireNonDup _) hnd
                          rw [hs6] at hnd; rw [hnd] at h; dsimp only at h
                          cases hwr1 : (AccountView.requireWritable multisig) s with
                          | err e st => rw [hwr1] at h; cases h
                          | ok _ s7 =>
                              have hs7 : s7 = s := PureM.eq_state (PureM.requireWritable _) hwr1
                              rw [hs7] at hwr1; rw [hwr1] at h; dsimp only at h
                              cases hsig1 : (AccountView.requireSigner createKey) s with
                              | err e st => rw [hsig1] at h; cases h
                              | ok _ s8 =>
                                  have hs8 : s8 = s := PureM.eq_state (PureM.requireSigner _) hsig1
                                  rw [hs8] at hsig1; rw [hsig1] at h; dsimp only at h
                                  cases hsig2 : (AccountView.requireSigner creator) s with
                                  | err e st => rw [hsig2] at h; cases h
                                  | ok _ s9 =>
                                      have hs9 : s9 = s := PureM.eq_state (PureM.requireSigner _) hsig2
                                      rw [hs9] at hsig2; rw [hsig2] at h; dsimp only at h
                                      cases hwr2 : (AccountView.requireWritable creator) s with
                                      | err e st => rw [hwr2] at h; cases h
                                      | ok _ s10 =>
                                          have hs10 : s10 = s := PureM.eq_state (PureM.requireWritable _) hwr2
                                          rw [hs10] at hwr2; rw [hwr2] at h; dsimp only at h
                                          simp only [Bool.false_eq_true, ↓reduceIte, pure, SolanaM.bind] at h
                                          have hnd_v : s.readU8 multisig = ABI.nonDupMarker := by
                                            unfold AccountView.requireNonDup LeanSVM.rawLoadU8 SolanaM.require at hnd
                                            dsimp only [bind, SolanaM.bind, pure, SolanaM.pure] at hnd
                                            split at hnd <;> simp_all
                                          have hwr1_v : s.readU8 (multisig + ABI.accIsWritableOffset) ≠ 0 := by
                                            unfold AccountView.requireWritable AccountView.isWritable LeanSVM.rawLoadU8 SolanaM.require at hwr1
                                            dsimp only [bind, SolanaM.bind, pure, SolanaM.pure] at hwr1
                                            split at hwr1 <;> simp_all
                                          have hsig1_v : s.readU8 (createKey + ABI.accIsSignerOffset) ≠ 0 := by
                                            unfold AccountView.requireSigner AccountView.isSigner LeanSVM.rawLoadU8 SolanaM.require at hsig1
                                            dsimp only [bind, SolanaM.bind, pure, SolanaM.pure] at hsig1
                                            split at hsig1 <;> simp_all
                                          have hsig2_v : s.readU8 (creator + ABI.accIsSignerOffset) ≠ 0 := by
                                            unfold AccountView.requireSigner AccountView.isSigner LeanSVM.rawLoadU8 SolanaM.require at hsig2
                                            dsimp only [bind, SolanaM.bind, pure, SolanaM.pure] at hsig2
                                            split at hsig2 <;> simp_all
                                          have hwr2_v : s.readU8 (creator + ABI.accIsWritableOffset) ≠ 0 := by
                                            unfold AccountView.requireWritable AccountView.isWritable LeanSVM.rawLoadU8 SolanaM.require at hwr2
                                            dsimp only [bind, SolanaM.bind, pure, SolanaM.pure] at hwr2
                                            split at hwr2 <;> simp_all
                                          refine ⟨treasury, multisig, createKey, creator, sysProg,
                                            by simp [hs1], h2, h3, h4, h5,
                                            hnd_v, hwr1_v, hsig1_v, hsig2_v, hwr2_v, ?_⟩
                                          -- Step through argument parsing + `findMultisigBump` to reach the `curLen == 0` and `sysOwned` checks.
                                          cases ha1 : (Borsh.readOptionPubkey ixPtr ixLen 8) s with
                                          | err e st => rw [ha1] at h; cases h
                                          | ok _ sA1 =>
                                              rw [ha1] at h; dsimp only at h
                                              cases ha2 : (Borsh.readU16 ixPtr ixLen _) sA1 with
                                              | err e st => rw [ha2] at h; cases h
                                              | ok _ sA2 =>
                                                  rw [ha2] at h; dsimp only at h
                                                  cases ha3 : (Borsh.readU32 ixPtr ixLen _) sA2 with
                                                  | err e st => rw [ha3] at h; cases h
                                                  | ok _ sA3 =>
                                                      rw [ha3] at h; dsimp only at h
                                                      cases ha4 : (SolanaM.require _ _) sA3 with
                                                      | err e st => rw [ha4] at h; cases h
                                                      | ok _ sA4 =>
                                                          rw [ha4] at h; dsimp only at h
                                                          cases ha5 : (SolanaM.require _ _) sA4 with
                                                          | err e st => rw [ha5] at h; cases h
                                                          | ok _ sA5 =>
                                                              rw [ha5] at h; dsimp only at h
                                                              cases ha6 : (SolanaM.require _ _) sA5 with
                                                              | err e st => rw [ha6] at h; cases h
                                                              | ok _ sA6 =>
                                                                  rw [ha6] at h; dsimp only at h
                                                                  cases ha7 : (Borsh.readU32 ixPtr ixLen _) sA6 with
                                                                  | err e st => rw [ha7] at h; cases h
                                                                  | ok _ sA7 =>
                                                                      rw [ha7] at h; dsimp only at h
                                                                      cases ha8 : (Borsh.readOptionPubkey ixPtr ixLen _) sA7 with
                                                                      | err e st => rw [ha8] at h; cases h
                                                                      | ok _ sA8 =>
                                                                          rw [ha8] at h; dsimp only at h
                                                                          cases ha9 : (Borsh.skipOptionString ixPtr ixLen _) sA8 with
                                                                          | err e st => rw [ha9] at h; cases h
                                                                          | ok _ sA9 =>
                                                                              rw [ha9] at h; dsimp only at h
                                                                              cases ha10 : (SolanaM.require _ _) sA9 with
                                                                              | err e st => rw [ha10] at h; cases h
                                                                              | ok _ sA10 =>
                                                                                  rw [ha10] at h; dsimp only at h
                                                                                  cases ha11 : (stackAlloc 33) sA10 with
                                                                                  | err e st => rw [ha11] at h; cases h
                                                                                  | ok _ sA11 =>
                                                                                      rw [ha11] at h; dsimp only at h
                                                                                      split at h
                                                                                      · rename_i _ sPre _
                                                                                        dsimp only [AccountView.dataLen, LeanSVM.rawLoadU64, SolanaM.require] at h
                                                                                        by_cases hlen : (sPre.readU64 (multisig + ABI.accDataLenOffset) == 0) = true
                                                                                        · simp only [hlen, ↓reduceIte, SolanaM.pure, SolanaM.bind] at h
                                                                                          cases hz : Helpers.isZero32 (AccountView.ownerPtr multisig) sPre with
                                                                                          | err e st => rw [hz] at h; cases h
                                                                                          | ok bOwn sPre2 =>
                                                                                              have hsPre2 := PureM.eq_state (isZero32_pure _) hz
                                                                                              rw [hsPre2] at hz; rw [hz] at h; dsimp only at h
                                                                                              by_cases hown : bOwn = true
                                                                                              · subst hown
                                                                                                have hown0 : readPubkey sPre (multisig + ABI.accOwnerOffset) = LeanSVM.Verify.Pubkey.zero :=
                                                                                                  isZero32_true_implies_zero (AccountView.ownerPtr multisig) sPre hz
                                                                                                exact ⟨sPre, beq_iff_eq.mp hlen, hown0⟩
                                                                                              · simp only [hown, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h; cases h
                                                                                        · simp only [hlen, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h; cases h
                                                                                      · cases h

/-! ### 8. Vault Execution Writability, Signer & LUT Key-Binding Proofs -/

theorem validateMsgAccounts_writable_bound_at
    (staticKeysPtr msgAccsPtr pdaKeysPtr : Ptr)
    (numKeys totalWritableLookups numMsgAccs numPdaSigners : UInt64)
    (numSigners numWritableSigned numWritableUnsigned : UInt8)
    (i : UInt64) (s s' : SvmState)
    (hi : i < numMsgAccs)
    (hw : (if i < numKeys then
             if i < numSigners.toUInt64 then i < numWritableSigned.toUInt64
             else i - numSigners.toUInt64 < numWritableUnsigned.toUInt64
           else i < numKeys + totalWritableLookups))
    (h : Effects.VaultExec.validateMsgAccounts staticKeysPtr msgAccsPtr pdaKeysPtr
          numKeys totalWritableLookups numMsgAccs numPdaSigners
          numSigners numWritableSigned numWritableUnsigned i s = .ok () s') :
    let acc := s.readU64 (msgAccsPtr + i * 8)
    s.readU8 (acc + ABI.accIsWritableOffset) ≠ 0 := by
  unfold Effects.VaultExec.validateMsgAccounts at h
  simp only [hi, ↓reduceDIte, bind, SolanaM.bind, LeanSVM.rawLoadU64] at h
  by_cases hst : i < numKeys
  · simp only [hst, decide_true, ↓reduceIte] at hw h
    dsimp only [SolanaM.bind] at h
    cases hq : pubkeyEq (AccountView.keyPtr (s.readU64 (msgAccsPtr + i * 8))) (staticKeysPtr + i * 32) s with
    | err e st => rw [hq] at h; cases h
    | ok b s1 =>
        have hs1 := PureM.eq_state (PureM.pubkeyEq _ _) hq
        rw [hs1] at hq; rw [hq] at h; dsimp only [SolanaM.require] at h
        by_cases hb : b = true
        · simp only [hb, ↓reduceIte, SolanaM.pure, hw] at h
          dsimp only [SolanaM.bind] at h
          cases hr : (AccountView.requireWritable (s.readU64 (msgAccsPtr + i * 8))) s with
          | err e st => rw [hr] at h; cases h
          | ok _ s2 =>
              unfold AccountView.requireWritable AccountView.isWritable LeanSVM.rawLoadU8 SolanaM.require at hr
              dsimp only [bind, SolanaM.bind, pure, SolanaM.pure] at hr
              split at hr <;> simp_all
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h; cases h
  · simp only [hst, decide_false, Bool.false_eq_true, ↓reduceIte] at hw h
    simp only [hw, ↓reduceIte] at h
    dsimp only [SolanaM.bind] at h
    cases hr : (AccountView.requireWritable (s.readU64 (msgAccsPtr + i * 8))) s with
    | err e st => rw [hr] at h; cases h
    | ok _ s2 =>
        unfold AccountView.requireWritable AccountView.isWritable LeanSVM.rawLoadU8 SolanaM.require at hr
        dsimp only [bind, SolanaM.bind, pure, SolanaM.pure] at hr
        split at hr <;> simp_all

theorem validateMsgAccounts_all_writable_bound
    (staticKeysPtr msgAccsPtr pdaKeysPtr : Ptr)
    (numKeys totalWritableLookups numMsgAccs numPdaSigners : UInt64)
    (numSigners numWritableSigned numWritableUnsigned : UInt8)
    (i j : UInt64) (s s' : SvmState)
    (hle : i ≤ j) (hj : j < numMsgAccs)
    (hw : (if j < numKeys then
             if j < numSigners.toUInt64 then j < numWritableSigned.toUInt64
             else j - numSigners.toUInt64 < numWritableUnsigned.toUInt64
           else j < numKeys + totalWritableLookups))
    (h : Effects.VaultExec.validateMsgAccounts staticKeysPtr msgAccsPtr pdaKeysPtr
          numKeys totalWritableLookups numMsgAccs numPdaSigners
          numSigners numWritableSigned numWritableUnsigned i s = .ok () s') :
    let acc := s.readU64 (msgAccsPtr + j * 8)
    s.readU8 (acc + ABI.accIsWritableOffset) ≠ 0 := by
  by_cases hij : i = j
  · subst hij
    exact validateMsgAccounts_writable_bound_at staticKeysPtr msgAccsPtr pdaKeysPtr
      numKeys totalWritableLookups numMsgAccs numPdaSigners
      numSigners numWritableSigned numWritableUnsigned i s s' hj hw h
  · have hi : i < numMsgAccs := UInt64.lt_of_le_of_lt hle hj
    have hlt_ij : i < j := UInt64.lt_iff_le_and_ne.mpr ⟨hle, hij⟩
    have hlt_in : i.toNat < numMsgAccs.toNat := UInt64.lt_iff_toNat_lt.mp hi
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hsz : numMsgAccs.toNat < UInt64.size := numMsgAccs.toBitVec.isLt
    have hszVal : UInt64.size = 18446744073709551616 := rfl
    have hadd : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
    have hle' : i + 1 ≤ j := by
      rw [UInt64.le_iff_toNat_le, hadd]
      exact UInt64.lt_iff_toNat_lt.mp hlt_ij
    have hnext := validateMsgAccounts_step staticKeysPtr msgAccsPtr pdaKeysPtr
      numKeys totalWritableLookups numMsgAccs numPdaSigners
      numSigners numWritableSigned numWritableUnsigned i s s' hi h
    exact validateMsgAccounts_all_writable_bound staticKeysPtr msgAccsPtr pdaKeysPtr
      numKeys totalWritableLookups numMsgAccs numPdaSigners
      numSigners numWritableSigned numWritableUnsigned (i + 1) j s s' hle' hj hw hnext
termination_by numMsgAccs.toNat - i.toNat
decreasing_by
  have _hlt : i.toNat < numMsgAccs.toNat := UInt64.lt_iff_toNat_lt.mp hi
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have _hsz : numMsgAccs.toNat < UInt64.size := numMsgAccs.toBitVec.isLt
  have hszVal : UInt64.size = 18446744073709551616 := rfl
  have _hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

theorem validateMsgAccounts_signer_bound_at
    (staticKeysPtr msgAccsPtr pdaKeysPtr : Ptr)
    (numKeys totalWritableLookups numMsgAccs numPdaSigners : UInt64)
    (numSigners numWritableSigned numWritableUnsigned : UInt8)
    (i : UInt64) (s s' : SvmState)
    (hi : i < numMsgAccs) (hstatic : i < numKeys) (hsig : i < numSigners.toUInt64)
    (h : Effects.VaultExec.validateMsgAccounts staticKeysPtr msgAccsPtr pdaKeysPtr
          numKeys totalWritableLookups numMsgAccs numPdaSigners
          numSigners numWritableSigned numWritableUnsigned i s = .ok () s') :
    let acc := s.readU64 (msgAccsPtr + i * 8)
    s.readU8 (acc + ABI.accIsSignerOffset) ≠ 0 ∨
    Effects.VaultExec.matchesAnyPdaKey (AccountView.keyPtr acc) pdaKeysPtr 0 numPdaSigners s = .ok true s := by
  unfold Effects.VaultExec.validateMsgAccounts at h
  simp only [hi, hstatic, decide_true, ↓reduceDIte, ↓reduceIte, bind, SolanaM.bind, LeanSVM.rawLoadU64] at h
  cases hq : pubkeyEq (AccountView.keyPtr (s.readU64 (msgAccsPtr + i * 8))) (staticKeysPtr + i * 32) s with
  | err e st => rw [hq] at h; cases h
  | ok b s1 =>
      have hs1 := PureM.eq_state (PureM.pubkeyEq _ _) hq
      rw [hs1] at hq; rw [hq] at h; dsimp only [SolanaM.require] at h
      by_cases hb : b = true
      · simp only [hb, ↓reduceIte, SolanaM.pure] at h
        by_cases hwr : i < numWritableSigned.toUInt64
        · simp only [hsig, ↓reduceIte, hwr] at h
          dsimp only [SolanaM.bind] at h
          cases hr : (AccountView.requireWritable (s.readU64 (msgAccsPtr + i * 8))) s with
          | err e st => rw [hr] at h; cases h
          | ok _ s2 =>
              have hs2 := PureM.eq_state (PureM.requireWritable _) hr
              rw [hs2] at hr; rw [hr] at h
              simp only [hsig, decide_true, Bool.and_self, ↓reduceIte] at h
              dsimp only [SolanaM.bind] at h
              cases hs : AccountView.isSigner (s.readU64 (msgAccsPtr + i * 8)) s with
              | err e st => rw [hs] at h; cases h
              | ok outerSig s3 =>
                  have hs3 := PureM.eq_state (PureM.isSigner _) hs
                  rw [hs3] at hs; rw [hs] at h; dsimp only at h
                  by_cases ho : outerSig = true
                  · left
                    unfold AccountView.isSigner LeanSVM.rawLoadU8 at hs
                    cases hs; simpa using ho
                  · right
                    have hno : (!outerSig) = true := by simp [ho]
                    simp only [hno, ↓reduceIte] at h
                    dsimp only [SolanaM.bind] at h
                    cases hm : Effects.VaultExec.matchesAnyPdaKey
                        (AccountView.keyPtr (s.readU64 (msgAccsPtr + i * 8))) pdaKeysPtr 0 numPdaSigners s with
                    | err e st => rw [hm] at h; cases h
                    | ok pdaSig s4 =>
                        have hs4 := PureM.eq_state (matchesAnyPdaKey_pure _ _ _ _) hm
                        rw [hs4] at hm; rw [hm] at h; dsimp only [SolanaM.require] at h
                        by_cases hp : pdaSig = true
                        · rw [hp, hs4]
                        · simp only [hp, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h; cases h
        · simp only [hsig, ↓reduceIte, hwr, decide_true, Bool.and_self] at h
          dsimp only [SolanaM.bind] at h
          cases hs : AccountView.isSigner (s.readU64 (msgAccsPtr + i * 8)) s with
          | err e st => rw [hs] at h; cases h
          | ok outerSig s3 =>
              have hs3 := PureM.eq_state (PureM.isSigner _) hs
              rw [hs3] at hs; rw [hs] at h; dsimp only at h
              by_cases ho : outerSig = true
              · left
                unfold AccountView.isSigner LeanSVM.rawLoadU8 at hs
                cases hs; simpa using ho
              · right
                have hno : (!outerSig) = true := by simp [ho]
                simp only [hno, ↓reduceIte] at h
                dsimp only [SolanaM.bind] at h
                cases hm : Effects.VaultExec.matchesAnyPdaKey
                    (AccountView.keyPtr (s.readU64 (msgAccsPtr + i * 8))) pdaKeysPtr 0 numPdaSigners s with
                | err e st => rw [hm] at h; cases h
                | ok pdaSig s4 =>
                    have hs4 := PureM.eq_state (matchesAnyPdaKey_pure _ _ _ _) hm
                    rw [hs4] at hm; rw [hm] at h; dsimp only [SolanaM.require] at h
                    by_cases hp : pdaSig = true
                    · rw [hp, hs4]
                    · simp only [hp, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h; cases h
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h; cases h

theorem validateMsgAccounts_all_signers_bound
    (staticKeysPtr msgAccsPtr pdaKeysPtr : Ptr)
    (numKeys totalWritableLookups numMsgAccs numPdaSigners : UInt64)
    (numSigners numWritableSigned numWritableUnsigned : UInt8)
    (i j : UInt64) (s s' : SvmState)
    (hle : i ≤ j) (hj : j < numMsgAccs) (hstatic : j < numKeys) (hsig : j < numSigners.toUInt64)
    (h : Effects.VaultExec.validateMsgAccounts staticKeysPtr msgAccsPtr pdaKeysPtr
          numKeys totalWritableLookups numMsgAccs numPdaSigners
          numSigners numWritableSigned numWritableUnsigned i s = .ok () s') :
    let acc := s.readU64 (msgAccsPtr + j * 8)
    s.readU8 (acc + ABI.accIsSignerOffset) ≠ 0 ∨
    Effects.VaultExec.matchesAnyPdaKey (AccountView.keyPtr acc) pdaKeysPtr 0 numPdaSigners s = .ok true s := by
  by_cases hij : i = j
  · subst hij
    exact validateMsgAccounts_signer_bound_at staticKeysPtr msgAccsPtr pdaKeysPtr
      numKeys totalWritableLookups numMsgAccs numPdaSigners
      numSigners numWritableSigned numWritableUnsigned i s s' hj hstatic hsig h
  · have hi : i < numMsgAccs := UInt64.lt_of_le_of_lt hle hj
    have hlt_ij : i < j := UInt64.lt_iff_le_and_ne.mpr ⟨hle, hij⟩
    have hlt_in : i.toNat < numMsgAccs.toNat := UInt64.lt_iff_toNat_lt.mp hi
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hsz : numMsgAccs.toNat < UInt64.size := numMsgAccs.toBitVec.isLt
    have hszVal : UInt64.size = 18446744073709551616 := rfl
    have hadd : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
    have hle' : i + 1 ≤ j := by
      rw [UInt64.le_iff_toNat_le, hadd]
      exact UInt64.lt_iff_toNat_lt.mp hlt_ij
    have hnext := validateMsgAccounts_step staticKeysPtr msgAccsPtr pdaKeysPtr
      numKeys totalWritableLookups numMsgAccs numPdaSigners
      numSigners numWritableSigned numWritableUnsigned i s s' hi h
    exact validateMsgAccounts_all_signers_bound staticKeysPtr msgAccsPtr pdaKeysPtr
      numKeys totalWritableLookups numMsgAccs numPdaSigners
      numSigners numWritableSigned numWritableUnsigned (i + 1) j s s' hle' hj hstatic hsig hnext
termination_by numMsgAccs.toNat - i.toNat
decreasing_by
  have _hlt : i.toNat < numMsgAccs.toNat := UInt64.lt_iff_toNat_lt.mp hi
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have _hsz : numMsgAccs.toNat < UInt64.size := numMsgAccs.toBitVec.isLt
  have hszVal : UInt64.size = 18446744073709551616 := rfl
  have _hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

/-! ### 9. Handler-to-Model Refinement (`ProposalIx.proposalActivate`) -/

/-- Any successful `ProposalIx.proposalActivate` enforces initiate permission (`(mask &&& 1) ≠ 0`),
    draft status (`ProposalAcc.statusDraft`), non-staleness (`txIdx > staleIdx`), and writes
    `ProposalAcc.statusActive` to `proposal` in the post-state `s'`. -/
theorem proposalActivate_enforces_draft_nonstale_and_activates
    (a0 : AccountView) (progId : Ptr) (s s' : SvmState)
    (h : ProposalIx.proposalActivate a0 progId s = .ok () s') :
    ∃ member proposal sMid msBumpOff idx mask,
      AccountView.nextCursor a0 s = .ok member s ∧
      AccountView.nextCursor member s = .ok proposal s ∧
      MultisigAcc.validateAndBumpOff a0 progId s = .ok msBumpOff sMid ∧
      (∃ sMid2 sMid3,
        MultisigAcc.findMember a0 msBumpOff (AccountView.keyPtr member) sMid2 = .ok (true, idx, mask) sMid3 ∧
        (mask &&& 1) ≠ 0 ∧
        sMid3.readU8 (AccountView.dataPtr proposal + ProposalAcc.offStatus) = ProposalAcc.statusDraft ∧
        sMid3.readU64 (AccountView.dataPtr proposal + ProposalAcc.offTxIndex) >
          sMid3.readU64 (AccountView.dataPtr a0 + MultisigAcc.offStaleTxIndex) ∧
        ((AccountView.dataPtr proposal + ProposalAcc.offStatus).toNat + 9 ≤ 2 ^ 64 →
          s'.readU8 (AccountView.dataPtr proposal + ProposalAcc.offStatus) = ProposalAcc.statusActive)) := by
  unfold ProposalIx.proposalActivate at h
  dsimp only [bind, SolanaM.bind] at h
  cases h1 : AccountView.nextCursor a0 s with
  | err e st => rw [h1] at h; cases h
  | ok member s1 =>
      have hs1 := PureM.eq_state (PureM.nextCursor _) h1
      rw [hs1] at h1; rw [h1] at h; dsimp only at h
      cases h2 : AccountView.nextCursor member s with
      | err e st => rw [h2] at h; cases h
      | ok proposal s2 =>
          have hs2 := PureM.eq_state (PureM.nextCursor _) h2
          rw [hs2] at h2; rw [h2] at h; dsimp only at h
          cases hnd0 : (AccountView.requireNonDup a0) s with
          | err e st => rw [hnd0] at h; cases h
          | ok _ s3 =>
              have hs3 := PureM.eq_state (PureM.requireNonDup _) hnd0
              rw [hs3] at hnd0; rw [hnd0] at h; dsimp only at h
              cases hsig : (AccountView.requireSigner member) s with
              | err e st => rw [hsig] at h; cases h
              | ok _ s4 =>
                  have hs4 := PureM.eq_state (PureM.requireSigner _) hsig
                  rw [hs4] at hsig; rw [hsig] at h; dsimp only at h
                  cases hnd1 : (AccountView.requireNonDup proposal) s with
                  | err e st => rw [hnd1] at h; cases h
                  | ok _ s5 =>
                      have hs5 := PureM.eq_state (PureM.requireNonDup _) hnd1
                      rw [hs5] at hnd1; rw [hnd1] at h; dsimp only at h
                      cases hwr : (AccountView.requireWritable proposal) s with
                      | err e st => rw [hwr] at h; cases h
                      | ok _ s6 =>
                          have hs6 := PureM.eq_state (PureM.requireWritable _) hwr
                          rw [hs6] at hwr; rw [hwr] at h; dsimp only at h
                          cases hms : MultisigAcc.validateAndBumpOff a0 progId s with
                          | err e st => rw [hms] at h; cases h
                          | ok msBumpOff sMid =>
                              rw [hms] at h; dsimp only at h
                              cases hpr : ProposalAcc.validateAndBumpOff proposal (AccountView.keyPtr a0) progId sMid with
                              | err e st => rw [hpr] at h; cases h
                              | ok _ sMid2 =>
                                  rw [hpr] at h; dsimp only at h
                                  cases hfm : MultisigAcc.findMember a0 msBumpOff (AccountView.keyPtr member) sMid2 with
                                  | err e st => rw [hfm] at h; cases h
                                  | ok res sMid3 =>
                                      rcases res with ⟨isMem, idx, mask⟩
                                      rw [hfm] at h; dsimp only [SolanaM.require] at h
                                      by_cases hisMem : isMem = true
                                      · simp only [hisMem, ↓reduceIte, SolanaM.pure] at h
                                        by_cases hmask : ((mask &&& 1) != 0) = true
                                        · simp only [hmask, ↓reduceIte, SolanaM.pure, LeanSVM.rawLoadU8,
                                            LeanSVM.rawLoadU64] at h
                                          by_cases hst : (sMid3.readU8 (AccountView.dataPtr proposal + ProposalAcc.offStatus) ==
                                              ProposalAcc.statusDraft) = true
                                          · simp only [hst, ↓reduceIte, SolanaM.pure] at h
                                            by_cases hstale : sMid3.readU64 (AccountView.dataPtr proposal + ProposalAcc.offTxIndex) >
                                                sMid3.readU64 (AccountView.dataPtr a0 + MultisigAcc.offStaleTxIndex)
                                            · simp only [hstale, decide_true, ↓reduceIte, SolanaM.pure, Helpers.getClockTimestamp,
                                                bind, SolanaM.bind] at h
                                              cases hclk : stackAlloc 40 sMid3 with
                                              | err e st => rw [hclk] at h; cases h
                                              | ok buf sClk0 =>
                                                  rw [hclk] at h; dsimp only at h
                                                  cases hgc : getClock buf sClk0 with
                                                  | err e st => rw [hgc] at h; cases h
                                                  | ok rc sClk =>
                                                      rw [hgc] at h; dsimp only [SolanaM.require] at h
                                                      by_cases hrc : (rc == 0) = true
                                                      · simp only [hrc, ↓reduceIte, SolanaM.pure, LeanSVM.rawLoadU64,
                                                          LeanSVM.rawStoreU8, LeanSVM.rawStoreU64] at h
                                                        cases h
                                                        refine ⟨member, proposal, sMid, msBumpOff, idx, mask,
                                                          by simp [hs1], h2, rfl, sMid2, sMid3, by simpa [hisMem] using hfm,
                                                          by simpa using hmask, beq_iff_eq.mp hst,
                                                          hstale, fun hnw => ?_⟩
                                                        have h1u : (1 : UInt64).toNat = 1 := rfl
                                                        have hts : AccountView.dataPtr proposal + ProposalAcc.offTs =
                                                            AccountView.dataPtr proposal + ProposalAcc.offStatus + 1 := by
                                                          change AccountView.dataPtr proposal + 49 = AccountView.dataPtr proposal + 48 + 1
                                                          bv_decide
                                                        have htsN : (AccountView.dataPtr proposal + ProposalAcc.offTs).toNat =
                                                            (AccountView.dataPtr proposal + ProposalAcc.offStatus).toNat + 1 := by
                                                          rw [hts, UInt64.toNat_add, h1u, Nat.mod_eq_of_lt (by omega)]
                                                        have hnw' : (AccountView.dataPtr proposal + ProposalAcc.offTs).toNat + 8 ≤ 2 ^ 64 := by
                                                          rw [htsN]; omega
                                                        unfold SvmState.readU8
                                                        rw [mem_writeU64_outside_span _ (AccountView.dataPtr proposal + ProposalAcc.offTs)
                                                          (AccountView.dataPtr proposal + ProposalAcc.offStatus) _ hnw' ?_]
                                                        · simp [SvmState.writeU8]
                                                        · intro ⟨h1, _⟩
                                                          have h1n := UInt64.le_iff_toNat_le.mp h1
                                                          rw [htsN] at h1n
                                                          omega
                                                      · simp only [hrc, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h; cases h
                                            · simp only [hstale, decide_false, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h; cases h
                                          · simp only [hst, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h; cases h
                                        · simp only [hmask, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h; cases h
                                      · simp only [hisMem, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h; cases h

end LeanMultisig.Program.Verify
