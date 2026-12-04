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

/-! ### 5. Account-to-Model State Relation & Transition Preservation -/

/-- Concrete wire-level snapshot of a `Proposal` account header and vote lists. -/
structure ProposalWireSnapshot where
  multisigKey : Pubkey
  txIndex     : Nat
  statusTag   : UInt8
  approved    : List Pubkey
  rejected    : List Pubkey
  cancelled   : List Pubkey

/-- State relation linking an on-chain `ProposalWireSnapshot` to a `Model.Proposal`. -/
def ProposalStateRel (w : ProposalWireSnapshot) (p : Proposal) : Prop :=
  w.multisigKey = p.multisig ∧
  w.txIndex = p.transactionIndex ∧
  w.statusTag = encodeStatusTag p.status ∧
  w.approved = p.approved ∧
  w.rejected = p.rejected ∧
  w.cancelled = p.cancelled

/-- Concrete wire-level snapshot of a `Multisig` account. -/
structure MultisigWireSnapshot where
  threshold     : Nat
  txIndex       : Nat
  staleTxIndex  : Nat
  members       : List Member

/-- State relation linking an on-chain `MultisigWireSnapshot` to a `Model.Multisig`. -/
def MultisigStateRel (w : MultisigWireSnapshot) (m : Multisig) : Prop :=
  w.threshold = m.threshold ∧
  w.txIndex = m.transactionIndex ∧
  w.staleTxIndex = m.staleTransactionIndex ∧
  w.members = m.members

/-- Initial proposal creation produces a valid state-related `Proposal` with empty vote lists. -/
theorem proposalCreate_init_rel (msKey : Pubkey) (txIdx : Nat) (ts : Int) (isDraft : Bool) :
    let st : ProposalStatus := if isDraft then .draft ts else .active ts
    let p : Proposal :=
      { multisig := msKey
      , transactionIndex := txIdx
      , status := st
      , approved := []
      , rejected := []
      , cancelled := [] }
    let w : ProposalWireSnapshot :=
      { multisigKey := msKey
      , txIndex := txIdx
      , statusTag := if isDraft then ProposalAcc.statusDraft else ProposalAcc.statusActive
      , approved := []
      , rejected := []
      , cancelled := [] }
    ProposalStateRel w p ∧ p.approved.Nodup ∧ p.rejected.Nodup := by
  cases isDraft <;> simp [ProposalStateRel, encodeStatusTag]

/-- Any `Proposal` related to a wire snapshot with `statusTag = statusApproved`
    satisfies `p.status = .approved _`. -/
theorem proposalStateRel_approved_iff (w : ProposalWireSnapshot) (p : Proposal)
    (hrel : ProposalStateRel w p) :
    w.statusTag = ProposalAcc.statusApproved ↔ ∃ ts, p.status = .approved ts := by
  rcases hrel with ⟨_, _, hst, _⟩
  rw [hst]
  cases hp : p.status <;> simp [encodeStatusTag, ProposalAcc.statusApproved,
    ProposalAcc.statusDraft, ProposalAcc.statusActive, ProposalAcc.statusRejected,
    ProposalAcc.statusExecuting, ProposalAcc.statusExecuted, ProposalAcc.statusCancelled]

/-- Static CPI account key & privilege binding soundness:
    when runtime key matches stored key (`keyEq = true`), outer signer matches
    `(isStaticSigner || isPdaSigner)`, and outer writability holds whenever
    `wireStaticWritable` requires it, the supplied CPI account satisfies both
    identity and privilege invariants. -/
def cpiAccountBound (keyEq isStaticSigner isPdaSigner outerSigner outerWritable : Bool)
    (accIdx numSigners numWritableSigned numWritableUnsigned : UInt8) : Bool :=
  keyEq &&
  (!(isStaticSigner && !isPdaSigner) || outerSigner) &&
  (!(wireStaticWritable accIdx numSigners numWritableSigned numWritableUnsigned) || outerWritable)

theorem cpiAccountBound_sound
    (keyEq isStaticSigner isPdaSigner outerSigner outerWritable : Bool)
    (accIdx numSigners numWritableSigned numWritableUnsigned : UInt8)
    (h : cpiAccountBound keyEq isStaticSigner isPdaSigner outerSigner outerWritable
          accIdx numSigners numWritableSigned numWritableUnsigned = true) :
    keyEq = true ∧
    (isStaticSigner = true → isPdaSigner = false → outerSigner = true) ∧
    (wireStaticWritable accIdx numSigners numWritableSigned numWritableUnsigned = true →
      outerWritable = true) := by
  unfold cpiAccountBound at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨⟨hkey, hsig⟩, hwr⟩
  refine ⟨hkey, ?_, ?_⟩
  · intro hs hp
    rcases hsig with hns | ho
    · simp [hs, hp] at hns
    · exact ho
  · intro hw
    rcases hwr with hnw | ho
    · simp [hw] at hnw
    · exact ho

/-! ### 6. Wire-to-Model Transition Refinement (`proposalActivate`, `vaultTransactionExecute`) -/

/-- Wire-to-model refinement for `proposal_activate`:
    when `wm` and `wp` relate to `m` and `p`, `memKey` is a member with wire `initiate` bit set,
    `wp.statusTag = statusDraft`, and `wp.txIndex > wm.staleTxIndex`, the abstract model transition
    `proposalActivate` succeeds and relates to the updated `statusActive` wire snapshot. -/
theorem proposalActivate_wire_refines_model
    (wm : MultisigWireSnapshot) (m : Multisig)
    (wp : ProposalWireSnapshot) (p : Proposal)
    (memKey : Pubkey) (mask : UInt8) (now : Int)
    (hmRel : MultisigStateRel wm m) (hpRel : ProposalStateRel wp p)
    (hMem : m.findMember memKey = some { key := memKey, permissions := decodePermissions mask })
    (hInit : (mask &&& 1) != 0)
    (hDraft : wp.statusTag = ProposalAcc.statusDraft)
    (hFresh : wp.txIndex > wm.staleTxIndex) :
    ∃ p',
      LeanMultisig.Model.proposalActivate m p memKey now = .ok p' ∧
      ProposalStateRel { wp with statusTag := ProposalAcc.statusActive } p' := by
  have hIsMem : m.isMember memKey = true := by
    simp [Multisig.isMember, hMem]
  have hHasInit : m.memberHasPermission memKey .initiate = true := by
    simp [Multisig.memberHasPermission, hMem, ← wire_initiate_bit mask, hInit]
  have hNotStale : ¬ (p.transactionIndex ≤ m.staleTransactionIndex) := by
    rcases hmRel with ⟨_, _, hst, _⟩
    rcases hpRel with ⟨_, htx, _⟩
    omega
  rcases hpRel with ⟨hms, htx, hst, hap, hrj, hcn⟩
  rw [hDraft] at hst
  cases hpst : p.status with
  | draft ts =>
      refine ⟨{ p with status := .active now }, ?_, ?_⟩
      · simp [LeanMultisig.Model.proposalActivate, hIsMem, hHasInit, hNotStale, hpst]
      · exact ⟨hms, htx, rfl, hap, hrj, hcn⟩
  | active _ | rejected _ | approved _ | executing | executed _ | cancelled _ =>
      simp [hpst, encodeStatusTag, ProposalAcc.statusDraft, ProposalAcc.statusActive,
        ProposalAcc.statusRejected, ProposalAcc.statusApproved, ProposalAcc.statusExecuting,
        ProposalAcc.statusExecuted, ProposalAcc.statusCancelled] at hst

/-- Wire-to-model refinement for `vault_transaction_execute` (including stale-approved parity):
    when `wm` and `wp` relate to `m` and `p`, `memKey` is a member with wire `execute` bit set,
    `wp.statusTag = statusApproved`, and `now - approvedTs ≥ m.timeLock`, the abstract model
    transition `vaultTransactionExecute` succeeds (even if `wp.txIndex ≤ wm.staleTxIndex`)
    and relates to the updated `statusExecuted` wire snapshot. -/
theorem vaultTransactionExecute_wire_refines_model
    (wm : MultisigWireSnapshot) (m : Multisig)
    (wp : ProposalWireSnapshot) (p : Proposal)
    (memKey : Pubkey) (mask : UInt8) (approvedTs now : Int)
    (_hmRel : MultisigStateRel wm m) (hpRel : ProposalStateRel wp p)
    (hMem : m.findMember memKey = some { key := memKey, permissions := decodePermissions mask })
    (hExec : (mask &&& 4) != 0)
    (hStatus : p.status = .approved approvedTs)
    (_hApprovedTag : wp.statusTag = ProposalAcc.statusApproved)
    (hTimeLock : now - approvedTs ≥ Int.ofNat m.timeLock) :
    ∃ p',
      LeanMultisig.Model.vaultTransactionExecute m p memKey now = .ok p' ∧
      ProposalStateRel { wp with statusTag := ProposalAcc.statusExecuted } p' := by
  have hIsMem : m.isMember memKey = true := by
    simp [Multisig.isMember, hMem]
  have hHasExec : m.memberHasPermission memKey .execute = true := by
    simp [Multisig.memberHasPermission, hMem, ← wire_execute_bit mask, hExec]
  have hTl : ¬ (now - approvedTs < Int.ofNat m.timeLock) := by omega
  rcases hpRel with ⟨hms, htx, _, hap, hrj, hcn⟩
  refine ⟨{ p with status := .executed now }, ?_, ?_⟩
  · simp [LeanMultisig.Model.vaultTransactionExecute, hIsMem, hHasExec, hStatus]
    omega
  · exact ⟨hms, htx, rfl, hap, hrj, hcn⟩

end LeanMultisig.Model.Refinement
