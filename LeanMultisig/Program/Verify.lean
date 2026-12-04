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

end LeanMultisig.Program.Verify
