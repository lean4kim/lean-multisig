/-
  LeanMultisig.Model.Refinement
  Formal refinement bridges connecting the on-chain sBPF wire/bitmask/layout encodings
  (`LeanMultisig.Program.Accounts`, `ProposalIx`, `VaultIx`, `ConfigIx`) to the
  abstract state machine (`LeanMultisig.Model`).
-/
import LeanMultisig.Model.Types
import LeanMultisig.Model.StateMachine
import LeanMultisig.Program.Accounts

namespace LeanMultisig.Model.Refinement

open LeanMultisig.Model
open LeanMultisig.Program.Accounts

/-! ### 1. Permission Bitmask Refinement -/

/-- Decode an on-chain 8-bit `Permissions.mask` into the abstract `Permissions`. -/
def decodePermissions (mask : UInt8) : Permissions :=
  { mask := mask.toNat }

private theorem wire_initiate_fin :
    ∀ m : Fin 256, ((UInt8.ofNat m.1 &&& 1) != 0) = (decodePermissions (UInt8.ofNat m.1)).has .initiate := by
  decide +kernel

private theorem wire_vote_fin :
    ∀ m : Fin 256, ((UInt8.ofNat m.1 &&& 2) != 0) = (decodePermissions (UInt8.ofNat m.1)).has .vote := by
  decide +kernel

private theorem wire_execute_fin :
    ∀ m : Fin 256, ((UInt8.ofNat m.1 &&& 4) != 0) = (decodePermissions (UInt8.ofNat m.1)).has .execute := by
  decide +kernel

private theorem wire_initiate_or_vote_fin :
    ∀ m : Fin 256, ((UInt8.ofNat m.1 &&& 3) != 0) =
      ((decodePermissions (UInt8.ofNat m.1)).has .initiate ||
       (decodePermissions (UInt8.ofNat m.1)).has .vote) := by
  decide +kernel

private theorem uint8_eq_ofNat (x : UInt8) : UInt8.ofNat x.toNat = x :=
  UInt8.ofNat_toNat

theorem wire_initiate_bit (mask : UInt8) :
    ((mask &&& 1) != 0) = (decodePermissions mask).has .initiate := by
  have h := wire_initiate_fin ⟨mask.toNat, mask.toBitVec.isLt⟩
  simpa [uint8_eq_ofNat] using h

theorem wire_vote_bit (mask : UInt8) :
    ((mask &&& 2) != 0) = (decodePermissions mask).has .vote := by
  have h := wire_vote_fin ⟨mask.toNat, mask.toBitVec.isLt⟩
  simpa [uint8_eq_ofNat] using h

theorem wire_execute_bit (mask : UInt8) :
    ((mask &&& 4) != 0) = (decodePermissions mask).has .execute := by
  have h := wire_execute_fin ⟨mask.toNat, mask.toBitVec.isLt⟩
  simpa [uint8_eq_ofNat] using h

theorem wire_initiate_or_vote_bit (mask : UInt8) :
    ((mask &&& 3) != 0) =
      ((decodePermissions mask).has .initiate || (decodePermissions mask).has .vote) := by
  have h := wire_initiate_or_vote_fin ⟨mask.toNat, mask.toBitVec.isLt⟩
  simpa [uint8_eq_ofNat] using h

/-! ### 2. Proposal Status Tag Refinement -/

def encodeStatusTag : ProposalStatus → UInt8
  | .draft _     => ProposalAcc.statusDraft
  | .active _    => ProposalAcc.statusActive
  | .rejected _  => ProposalAcc.statusRejected
  | .approved _  => ProposalAcc.statusApproved
  | .executing   => ProposalAcc.statusExecuting
  | .executed _  => ProposalAcc.statusExecuted
  | .cancelled _ => ProposalAcc.statusCancelled

theorem wire_status_terminal_iff (s : ProposalStatus) :
    let t := encodeStatusTag s
    (t == ProposalAcc.statusRejected || t == ProposalAcc.statusExecuted || t == ProposalAcc.statusCancelled) =
      s.isTerminal := by
  cases s <;> rfl

/-! ### 3. Cutoff Arithmetic Refinement (`UInt32` ↔ `Nat`) -/

theorem wire_cutoff_eq_model (nMembers threshold : Nat)
    (hle : threshold ≤ nMembers) (hpos : 1 ≤ threshold) (hbound : nMembers < 4294967296) :
    (UInt32.ofNat nMembers - UInt32.ofNat threshold + 1).toNat = nMembers - threshold + 1 := by
  have hn : (UInt32.ofNat nMembers).toNat = nMembers := by
    simp [Nat.mod_eq_of_lt hbound]
  have ht : (UInt32.ofNat threshold).toNat = threshold := by
    simp [Nat.mod_eq_of_lt (by omega : threshold < 4294967296)]
  have h1 : (1 : UInt32).toNat = 1 := rfl
  have hsub : (UInt32.ofNat nMembers - UInt32.ofNat threshold).toNat = nMembers - threshold := by
    rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [hn, ht]; exact hle)), hn, ht]
  rw [UInt32.toNat_add, hsub, h1, Nat.mod_eq_of_lt (by omega)]

/-! ### 4. CPI Account Writability Refinement -/

def wireStaticWritable (accIdx numSigners numWritableSigned numWritableUnsigned : UInt8) : Bool :=
  if accIdx < numSigners then
    accIdx < numWritableSigned
  else
    (accIdx - numSigners) < numWritableUnsigned

theorem wireStaticWritable_spec (accIdx numSigners numWritableSigned numWritableUnsigned : UInt8) :
    wireStaticWritable accIdx numSigners numWritableSigned numWritableUnsigned = true ↔
      (accIdx.toNat < numSigners.toNat ∧ accIdx.toNat < numWritableSigned.toNat) ∨
      (numSigners.toNat ≤ accIdx.toNat ∧ accIdx.toNat - numSigners.toNat < numWritableUnsigned.toNat) := by
  unfold wireStaticWritable
  by_cases h : accIdx < numSigners
  · have hlt : accIdx.toNat < numSigners.toNat := UInt8.lt_iff_toNat_lt.mp h
    simp [h, UInt8.lt_iff_toNat_lt]
    omega
  · have hge : numSigners.toNat ≤ accIdx.toNat :=
      Nat.le_of_not_lt (fun hlt => h (UInt8.lt_iff_toNat_lt.mpr hlt))
    have hsub : (accIdx - numSigners).toNat = accIdx.toNat - numSigners.toNat :=
      UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr hge)
    simp [h, UInt8.lt_iff_toNat_lt, hsub]
    omega

end LeanMultisig.Model.Refinement
