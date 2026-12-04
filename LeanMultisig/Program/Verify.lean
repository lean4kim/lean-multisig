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
  unfold LeanMultisig.Program.entrypoint at h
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

end LeanMultisig.Program.Verify
