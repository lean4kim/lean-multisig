/-
  LeanMultisig.Model.Proofs
  Kernel-checked security invariants for the Squads v4-aligned multisig state machine.
  Zero `sorry`s — every theorem is verified by Lean's kernel.
-/
import LeanMultisig.Model.StateMachine

namespace LeanMultisig.Model.Proofs

open LeanMultisig.Model

/-! ### 1. Multisig Invariant Soundness & No Self-Brick -/

theorem checkInvariant_sound (m : Multisig) (h : m.checkInvariant = true) : m.Valid := by
  unfold Multisig.checkInvariant at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  refine ⟨h1, h2, ?_, h4, h5, h6, h7, h8, h9, h10⟩
  intro mem hmem
  have hv := h3 mem hmem
  unfold Permissions.isValid at hv
  exact of_decide_eq_true hv

theorem multisigCreate_valid
    (createKey configAuthority : Pubkey)
    (threshold timeLock : Nat)
    (rentCollector : Option Pubkey)
    (members : List Member)
    (m : Multisig)
    (h : multisigCreate createKey configAuthority threshold timeLock rentCollector members = .ok m) :
    m.Valid := by
  unfold multisigCreate at h
  dsimp only at h
  split at h
  · rename_i hinv
    cases h
    exact checkInvariant_sound _ hinv
  · cases h

/-! ### 2. Quorum & Rejection Cutoff Soundness -/

theorem cutoff_pos (m : Multisig) : m.cutoff ≥ 1 := by
  unfold Multisig.cutoff
  omega

theorem cutoff_add_threshold (m : Multisig) (hv : m.Valid) :
    m.threshold + m.cutoff = m.numVoters + 1 := by
  unfold Multisig.cutoff
  have hle := hv.thresholdLeVoters
  omega

/-- Because `cutoff = numVoters - threshold + 1`, disjoint approval and rejection sets
    drawn from `numVoters` cannot simultaneously reach `threshold` and `cutoff`. -/
theorem approve_and_reject_cannot_both_reach_quorum
    (m : Multisig) (hv : m.Valid) (approvals rejections : Nat)
    (hdisjoint : approvals + rejections ≤ m.numVoters) :
    ¬ (approvals ≥ m.threshold ∧ rejections ≥ m.cutoff) := by
  have hsum := cutoff_add_threshold m hv
  omega

/-! ### 3. Vote Set Helpers (`insertKeySorted`, `removeKey`) -/

theorem mem_insertKeySorted (k x : Pubkey) :
    ∀ xs : List Pubkey, x ∈ insertKeySorted k xs ↔ x = k ∨ x ∈ xs
  | [] => by simp [insertKeySorted]
  | y :: ys => by
      unfold insertKeySorted
      by_cases hlt : k < y
      · simp [hlt]
      · by_cases heq : k == y
        · have hky : k = y := beq_iff_eq.mp heq
          subst hky
          simp [hlt]
        · simp only [hlt, heq, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
          rw [mem_insertKeySorted k x ys]
          constructor
          · rintro (rfl | rfl | hmem)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr hmem)
          · rintro (rfl | rfl | hmem)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr hmem)

theorem mem_removeKey_imp (k x : Pubkey) :
    ∀ xs : List Pubkey, x ∈ removeKey k xs → x ∈ xs
  | [] => by simp [removeKey]
  | y :: ys => by
      unfold removeKey
      by_cases hy : y == k
      · simp only [hy, ↓reduceIte]
        intro hx
        exact List.mem_cons_of_mem y hx
      · simp only [hy, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
        rintro (rfl | hx)
        · exact Or.inl rfl
        · exact Or.inr (mem_removeKey_imp k x ys hx)

theorem not_mem_removeKey_of_nodup (k : Pubkey) :
    ∀ xs : List Pubkey, xs.Nodup → k ∉ removeKey k xs
  | [], _ => by simp [removeKey]
  | y :: ys, hnd => by
      rw [List.nodup_cons] at hnd
      unfold removeKey
      by_cases hy : y == k
      · have hyk : y = k := beq_iff_eq.mp hy
        subst hyk
        simp [hnd.1]
      · have hne : y ≠ k := fun h => hy (beq_iff_eq.mpr h)
        simp only [hy, Bool.false_eq_true, ↓reduceIte, List.mem_cons, not_or]
        exact ⟨Ne.symm hne, not_mem_removeKey_of_nodup k ys hnd.2⟩

theorem nodup_removeKey (k : Pubkey) :
    ∀ xs : List Pubkey, xs.Nodup → (removeKey k xs).Nodup
  | [], _ => by simp [removeKey]
  | y :: ys, hnd => by
      rw [List.nodup_cons] at hnd
      unfold removeKey
      by_cases hy : y == k
      · simp [hy, hnd.2]
      · simp only [hy, Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
        exact ⟨fun hy' => hnd.1 (mem_removeKey_imp k y ys hy'), nodup_removeKey k ys hnd.2⟩

theorem nodup_insertKeySorted_of_not_mem (k : Pubkey) :
    ∀ xs : List Pubkey, xs.Nodup → k ∉ xs → (insertKeySorted k xs).Nodup
  | [], _, _ => by simp [insertKeySorted]
  | y :: ys, hnd, hnot => by
      rw [List.nodup_cons] at hnd
      simp only [List.mem_cons, not_or] at hnot
      unfold insertKeySorted
      by_cases hlt : k < y
      · simp only [hlt, ↓reduceIte, List.nodup_cons]
        exact ⟨by simp [hnot.1, hnot.2], hnd.1, hnd.2⟩
      · have heq : (k == y) = false := beq_false_of_ne hnot.1
        simp only [hlt, heq, Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
        refine ⟨?_, nodup_insertKeySorted_of_not_mem k ys hnd.2 hnot.2⟩
        intro hy'
        rw [mem_insertKeySorted] at hy'
        cases hy' with
        | inl h => exact hnot.1 h.symm
        | inr h => exact hnd.1 h

theorem length_insertKeySorted_of_not_mem (k : Pubkey) :
    ∀ xs : List Pubkey, k ∉ xs → (insertKeySorted k xs).length = xs.length + 1
  | [], _ => by simp [insertKeySorted]
  | y :: ys, hnot => by
      simp only [List.mem_cons, not_or] at hnot
      unfold insertKeySorted
      by_cases hlt : k < y
      · simp [hlt]
      · have heq : (k == y) = false := beq_false_of_ne hnot.1
        simp only [hlt, heq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        rw [length_insertKeySorted_of_not_mem k ys hnot.2]

/-! ### 4. Vote Disjointness & No-Duplicate Preservation -/

theorem proposalApprove_preserves_disjoint_and_nodup
    (m : Multisig) (p p' : Proposal) (member : Pubkey) (now : Int)
    (hndA : p.approved.Nodup)
    (hndR : p.rejected.Nodup)
    (hdisj : ∀ k, k ∈ p.approved → k ∉ p.rejected)
    (h : proposalApprove m p member now = .ok p') :
    p'.approved.Nodup ∧ p'.rejected.Nodup ∧ (∀ k, k ∈ p'.approved → k ∉ p'.rejected) := by
  unfold proposalApprove at h
  split at h; · cases h
  split at h; · cases h
  cases hst : p.status with
  | active ts =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      rename_i _ _ _ hnotA
      have hnotMem : member ∉ p.approved := by
        intro hmem
        exact hnotA (List.contains_iff_mem.mpr hmem)
      cases h
      refine ⟨nodup_insertKeySorted_of_not_mem member p.approved hndA hnotMem,
              nodup_removeKey member p.rejected hndR, ?_⟩
      intro k hk hkr
      rw [mem_insertKeySorted] at hk
      cases hk with
      | inl hkm =>
          subst hkm
          exact not_mem_removeKey_of_nodup k p.rejected hndR hkr
      | inr hka =>
          exact hdisj k hka (mem_removeKey_imp member k p.rejected hkr)
  | _ => rw [hst] at h; cases h

theorem proposalReject_preserves_disjoint_and_nodup
    (m : Multisig) (p p' : Proposal) (member : Pubkey) (now : Int)
    (hndA : p.approved.Nodup)
    (hndR : p.rejected.Nodup)
    (hdisj : ∀ k, k ∈ p.approved → k ∉ p.rejected)
    (h : proposalReject m p member now = .ok p') :
    p'.approved.Nodup ∧ p'.rejected.Nodup ∧ (∀ k, k ∈ p'.approved → k ∉ p'.rejected) := by
  unfold proposalReject at h
  split at h; · cases h
  split at h; · cases h
  cases hst : p.status with
  | active ts =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      rename_i _ _ _ hnotR
      have hnotMem : member ∉ p.rejected := by
        intro hmem
        exact hnotR (List.contains_iff_mem.mpr hmem)
      cases h
      refine ⟨nodup_removeKey member p.approved hndA,
              nodup_insertKeySorted_of_not_mem member p.rejected hndR hnotMem, ?_⟩
      intro k hk hkr
      rw [mem_insertKeySorted] at hkr
      cases hkr with
      | inl hkm =>
          subst hkm
          exact not_mem_removeKey_of_nodup k p.approved hndA hk
      | inr hkr' =>
          exact hdisj k (mem_removeKey_imp member k p.approved hk) hkr'
  | _ => rw [hst] at h; cases h

/-! ### 5. Role Bitmask Isolation -/

theorem proposalCreate_requires_initiate_or_vote
    (m : Multisig) (multisigKey creator : Pubkey) (txIndex : Nat) (draft : Bool) (now : Int)
    (p : Proposal)
    (h : proposalCreate m multisigKey creator txIndex draft now = .ok p) :
    m.isMember creator = true ∧
      (m.memberHasPermission creator .initiate = true ∨ m.memberHasPermission creator .vote = true) := by
  unfold proposalCreate at h
  split at h; · cases h
  split at h; · cases h
  rename_i h1 h2
  simp only [Bool.not_eq_true'] at h1 h2
  exact ⟨by cases hmem : m.isMember creator <;> simp_all,
         by cases hi : m.memberHasPermission creator .initiate <;>
            cases hv : m.memberHasPermission creator .vote <;> simp_all⟩

theorem proposalActivate_requires_initiate
    (m : Multisig) (p p' : Proposal) (member : Pubkey) (now : Int)
    (h : proposalActivate m p member now = .ok p') :
    m.isMember member = true ∧ m.memberHasPermission member .initiate = true := by
  unfold proposalActivate at h
  split at h; · cases h
  split at h; · cases h
  rename_i h1 h2
  exact ⟨by cases hmem : m.isMember member <;> simp_all,
         by cases hperm : m.memberHasPermission member .initiate <;> simp_all⟩

theorem proposalApprove_requires_vote
    (m : Multisig) (p p' : Proposal) (member : Pubkey) (now : Int)
    (h : proposalApprove m p member now = .ok p') :
    m.isMember member = true ∧ m.memberHasPermission member .vote = true := by
  unfold proposalApprove at h
  split at h; · cases h
  split at h; · cases h
  rename_i h1 h2
  exact ⟨by cases hmem : m.isMember member <;> simp_all,
         by cases hperm : m.memberHasPermission member .vote <;> simp_all⟩

theorem proposalReject_requires_vote
    (m : Multisig) (p p' : Proposal) (member : Pubkey) (now : Int)
    (h : proposalReject m p member now = .ok p') :
    m.isMember member = true ∧ m.memberHasPermission member .vote = true := by
  unfold proposalReject at h
  split at h; · cases h
  split at h; · cases h
  rename_i h1 h2
  exact ⟨by cases hmem : m.isMember member <;> simp_all,
         by cases hperm : m.memberHasPermission member .vote <;> simp_all⟩

theorem proposalCancel_requires_vote
    (m : Multisig) (p p' : Proposal) (member : Pubkey) (now : Int)
    (h : proposalCancel m p member now = .ok p') :
    m.isMember member = true ∧ m.memberHasPermission member .vote = true := by
  unfold proposalCancel at h
  split at h; · cases h
  split at h; · cases h
  rename_i h1 h2
  exact ⟨by cases hmem : m.isMember member <;> simp_all,
         by cases hperm : m.memberHasPermission member .vote <;> simp_all⟩

theorem configTransactionExecute_requires_execute
    (m m' : Multisig) (p p' : Proposal) (member : Pubkey) (actions : List ConfigAction) (now : Int)
    (h : configTransactionExecute m p member actions now = .ok (m', p')) :
    m.isMember member = true ∧ m.memberHasPermission member .execute = true := by
  unfold configTransactionExecute at h
  split at h; · cases h
  split at h; · cases h
  rename_i h1 h2
  exact ⟨by cases hmem : m.isMember member <;> simp_all,
         by cases hperm : m.memberHasPermission member .execute <;> simp_all⟩

theorem vaultTransactionExecute_requires_execute
    (m : Multisig) (p p' : Proposal) (member : Pubkey) (now : Int)
    (h : vaultTransactionExecute m p member now = .ok p') :
    m.isMember member = true ∧ m.memberHasPermission member .execute = true := by
  unfold vaultTransactionExecute at h
  split at h; · cases h
  split at h; · cases h
  rename_i h1 h2
  exact ⟨by cases hmem : m.isMember member <;> simp_all,
         by cases hperm : m.memberHasPermission member .execute <;> simp_all⟩

/-! ### 6. Quorum, Timelock, and Stale-Transaction Enforcement -/

theorem proposalApprove_approved_implies_threshold
    (m : Multisig) (p p' : Proposal) (member : Pubkey) (now : Int) (ts : Int)
    (h : proposalApprove m p member now = .ok p')
    (happ : p'.status = .approved ts) :
    p'.approved.length ≥ m.threshold := by
  unfold proposalApprove at h
  split at h; · cases h
  split at h; · cases h
  cases hst : p.status with
  | active _ =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      dsimp only at happ
      split at happ
      · assumption
      · cases happ
  | _ => rw [hst] at h; cases h

theorem configTransactionExecute_requires_approved_and_timelock
    (m m' : Multisig) (p p' : Proposal) (member : Pubkey) (actions : List ConfigAction) (now : Int)
    (h : configTransactionExecute m p member actions now = .ok (m', p')) :
    ∃ ts, p.status = .approved ts ∧
          now - ts ≥ Int.ofNat m.timeLock ∧
          p.transactionIndex > m.staleTransactionIndex := by
  unfold configTransactionExecute at h
  split at h; · cases h
  split at h; · cases h
  cases hst : p.status with
  | approved ts =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      rename_i _ _ htl hstale
      exact ⟨ts, rfl, by omega, by omega⟩
  | _ => rw [hst] at h; cases h

theorem vaultTransactionExecute_requires_approved_and_timelock
    (m : Multisig) (p p' : Proposal) (member : Pubkey) (now : Int)
    (h : vaultTransactionExecute m p member now = .ok p') :
    ∃ ts, p.status = .approved ts ∧
          now - ts ≥ Int.ofNat m.timeLock := by
  unfold vaultTransactionExecute at h
  split at h; · cases h
  split at h; · cases h
  cases hst : p.status with
  | approved ts =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      rename_i _ _ htl
      exact ⟨ts, rfl, by omega⟩
  | _ => rw [hst] at h; cases h

theorem stale_blocks_approve
    (m : Multisig) (p : Proposal) (member : Pubkey) (now : Int)
    (hstale : p.transactionIndex ≤ m.staleTransactionIndex) :
    ∀ p', proposalApprove m p member now ≠ .ok p' := by
  intro p' h
  unfold proposalApprove at h
  split at h; · cases h
  split at h; · cases h
  cases hst : p.status with
  | active _ =>
      rw [hst] at h
      dsimp only at h
      cases h
  | _ => rw [hst] at h; cases h

theorem stale_blocks_reject
    (m : Multisig) (p : Proposal) (member : Pubkey) (now : Int)
    (hstale : p.transactionIndex ≤ m.staleTransactionIndex) :
    ∀ p', proposalReject m p member now ≠ .ok p' := by
  intro p' h
  unfold proposalReject at h
  split at h; · cases h
  split at h; · cases h
  cases hst : p.status with
  | active _ =>
      rw [hst] at h
      dsimp only at h
      cases h
  | _ => rw [hst] at h; cases h

theorem stale_blocks_config_execute
    (m : Multisig) (p : Proposal) (member : Pubkey) (actions : List ConfigAction) (now : Int)
    (hstale : p.transactionIndex ≤ m.staleTransactionIndex) :
    ∀ res, configTransactionExecute m p member actions now ≠ .ok res := by
  intro ⟨m', p'⟩ h
  obtain ⟨_, _, _, hgt⟩ := configTransactionExecute_requires_approved_and_timelock m m' p p' member actions now h
  omega

theorem approved_vault_execute_allows_stale
    (m : Multisig) (p : Proposal) (member : Pubkey) (now ts : Int)
    (hmem : m.isMember member = true)
    (hperm : m.memberHasPermission member .execute = true)
    (hst : p.status = .approved ts)
    (htl : now - ts ≥ Int.ofNat m.timeLock) :
    vaultTransactionExecute m p member now = .ok { p with status := .executed now } := by
  unfold vaultTransactionExecute
  simp [hmem, hperm, hst]
  omega

/-! ### 7. No Replay / Terminal State Absorption -/

theorem terminal_blocks_activate
    (m : Multisig) (p : Proposal) (member : Pubkey) (now : Int)
    (hterm : p.status.isTerminal = true) :
    ∀ p', proposalActivate m p member now ≠ .ok p' := by
  intro p' h
  unfold proposalActivate at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases hst : p.status with
  | rejected _ | executed _ | cancelled _ => rw [hst] at h; cases h
  | _ => rw [hst] at hterm; cases hterm

theorem terminal_blocks_approve
    (m : Multisig) (p : Proposal) (member : Pubkey) (now : Int)
    (hterm : p.status.isTerminal = true) :
    ∀ p', proposalApprove m p member now ≠ .ok p' := by
  intro p' h
  unfold proposalApprove at h
  split at h; · cases h
  split at h; · cases h
  cases hst : p.status with
  | rejected _ | executed _ | cancelled _ => rw [hst] at h; cases h
  | _ => rw [hst] at hterm; cases hterm

theorem terminal_blocks_reject
    (m : Multisig) (p : Proposal) (member : Pubkey) (now : Int)
    (hterm : p.status.isTerminal = true) :
    ∀ p', proposalReject m p member now ≠ .ok p' := by
  intro p' h
  unfold proposalReject at h
  split at h; · cases h
  split at h; · cases h
  cases hst : p.status with
  | rejected _ | executed _ | cancelled _ => rw [hst] at h; cases h
  | _ => rw [hst] at hterm; cases hterm

theorem terminal_blocks_cancel
    (m : Multisig) (p : Proposal) (member : Pubkey) (now : Int)
    (hterm : p.status.isTerminal = true) :
    ∀ p', proposalCancel m p member now ≠ .ok p' := by
  intro p' h
  unfold proposalCancel at h
  split at h; · cases h
  split at h; · cases h
  cases hst : p.status with
  | rejected _ | executed _ | cancelled _ => rw [hst] at h; cases h
  | _ => rw [hst] at hterm; cases hterm

theorem terminal_blocks_config_execute
    (m : Multisig) (p : Proposal) (member : Pubkey) (actions : List ConfigAction) (now : Int)
    (hterm : p.status.isTerminal = true) :
    ∀ res, configTransactionExecute m p member actions now ≠ .ok res := by
  intro ⟨m', p'⟩ h
  obtain ⟨ts, hst, _, _⟩ := configTransactionExecute_requires_approved_and_timelock m m' p p' member actions now h
  rw [hst] at hterm
  cases hterm

theorem terminal_blocks_vault_execute
    (m : Multisig) (p : Proposal) (member : Pubkey) (now : Int)
    (hterm : p.status.isTerminal = true) :
    ∀ p', vaultTransactionExecute m p member now ≠ .ok p' := by
  intro p' h
  obtain ⟨ts, hst, _⟩ := vaultTransactionExecute_requires_approved_and_timelock m p p' member now h
  rw [hst] at hterm
  cases hterm

/-! ### 8. Config Execution Preserves Multisig Validity & Invalidates Prior Transactions -/

theorem configTransactionExecute_preserves_valid
    (m m' : Multisig) (p p' : Proposal) (member : Pubkey) (actions : List ConfigAction) (now : Int)
    (h : configTransactionExecute m p member actions now = .ok (m', p')) :
    m'.Valid ∧ p'.status = .executed now := by
  unfold configTransactionExecute at h
  split at h; · cases h
  split at h; · cases h
  cases hst : p.status with
  | approved ts =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases hact : applyConfigActions m actions with
      | error e => rw [hact] at h; cases h
      | ok m1 =>
          rw [hact] at h
          dsimp only [bind, Except.bind] at h
          split at h
          · cases h
          · rename_i hinv
            cases h
            have htrue : m'.checkInvariant = true := by
              cases hb : m'.checkInvariant <;> simp_all
            exact ⟨checkInvariant_sound m' htrue, rfl⟩
  | _ => rw [hst] at h; cases h

theorem applyConfigAction_consensus_invalidates
    (m m' : Multisig) (action : ConfigAction)
    (hcons : action.invalidatesPrior = true)
    (h : applyConfigAction m action = .ok m') :
    m'.staleTransactionIndex = m.transactionIndex := by
  cases action with
  | addMember nm =>
      simp only [applyConfigAction] at h
      cases h
      rfl
  | removeMember om =>
      simp only [applyConfigAction] at h
      split at h
      · cases h
      · cases h; rfl
  | changeThreshold nt =>
      simp only [applyConfigAction] at h
      cases h
      rfl
  | setTimeLock tl =>
      simp only [applyConfigAction] at h
      cases h
      rfl
  | setRentCollector rc =>
      cases hcons

/-! ### 8. SetRentCollector, Controlled Multisig, Batch, and SpendingLimit Proofs -/

theorem setRentCollector_preserves_consensus
    (m m' : Multisig) (rc : Option Pubkey)
    (h : applyConfigAction m (.setRentCollector rc) = .ok m') :
    m'.threshold = m.threshold ∧
    m'.timeLock = m.timeLock ∧
    m'.transactionIndex = m.transactionIndex ∧
    m'.staleTransactionIndex = m.staleTransactionIndex ∧
    m'.members = m.members := by
  simp only [applyConfigAction] at h
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem controlledConfigAction_requires_authority
    (m m' : Multisig) (caller : Pubkey) (action : ConfigAction)
    (h : controlledConfigAction m caller action = .ok m') :
    m.configAuthority ≠ 0 ∧ caller = m.configAuthority := by
  unfold controlledConfigAction at h
  split at h
  · cases h
  · rename_i hne
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or] at hne
    exact ⟨hne.1, by by_cases hc : caller = m.configAuthority <;> simp_all⟩

theorem controlledConfigAction_preserves_valid
    (m m' : Multisig) (caller : Pubkey) (action : ConfigAction)
    (h : controlledConfigAction m caller action = .ok m') :
    m'.Valid := by
  unfold controlledConfigAction at h
  split at h
  · cases h
  · dsimp only [bind, Except.bind] at h
    cases hact : applyConfigAction m action with
    | error e => rw [hact] at h; cases h
    | ok m1 =>
        rw [hact] at h
        dsimp only at h
        split at h
        · cases h
        · cases h
          have htrue : m'.checkInvariant = true := by
            cases hb : m'.checkInvariant <;> simp_all
          exact checkInvariant_sound m' htrue

theorem batchAddTransaction_preserves_bound
    (b b' : Batch) (p : Proposal)
    (hinv : b.executedTransactionIndex ≤ b.size)
    (h : batchAddTransaction b p = .ok b') :
    b'.executedTransactionIndex ≤ b'.size := by
  unfold batchAddTransaction at h
  cases hst : p.status <;> rw [hst] at h <;> cases h
  simp only
  omega

theorem batchExecuteTransaction_preserves_bound
    (b b' : Batch) (done : Bool)
    (h : batchExecuteTransaction b = .ok (b', done)) :
    b'.executedTransactionIndex ≤ b'.size := by
  unfold batchExecuteTransaction at h
  split at h
  · cases h
  · cases h
    simp only
    omega

theorem spendingLimitUse_preserves_bound
    (sl sl' : SpendingLimit) (useAmount now : Nat)
    (hinv : sl.remainingAmount ≤ sl.amount)
    (h : spendingLimitUse sl useAmount now = .ok sl') :
    sl'.remainingAmount ≤ sl'.amount := by
  unfold spendingLimitUse at h
  dsimp only at h
  split at h
  · split at h
    · cases h
    · cases h
      simp only
      omega
  · split at h
    · cases h
    · cases h
      simp only
      omega

theorem spendingLimitUse_within_remaining
    (sl sl' : SpendingLimit) (useAmount now : Nat)
    (h : spendingLimitUse sl useAmount now = .ok sl') :
    sl'.amount = sl.amount ∧
    useAmount ≤ (if sl.periodSeconds > 0 ∧ now > sl.lastReset ∧ now - sl.lastReset > sl.periodSeconds
                 then sl.amount else sl.remainingAmount) := by
  unfold spendingLimitUse at h
  dsimp only at h
  by_cases hreset : (sl.periodSeconds > 0 && now > sl.lastReset && now - sl.lastReset > sl.periodSeconds) = true
  · simp only [hreset, ↓reduceIte] at h
    have hc : sl.periodSeconds > 0 ∧ now > sl.lastReset ∧ now - sl.lastReset > sl.periodSeconds := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hreset
    by_cases hgt : useAmount > sl.amount
    · simp [hgt] at h
    · simp [hgt] at h
      cases h
      simp [hc]
      omega
  · simp only [hreset, Bool.false_eq_true, ↓reduceIte] at h
    have hc : ¬(sl.periodSeconds > 0 ∧ now > sl.lastReset ∧ now - sl.lastReset > sl.periodSeconds) := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hreset
    by_cases hgt : useAmount > sl.remainingAmount
    · simp [hgt] at h
    · simp [hgt] at h
      cases h
      simp [hc]
      omega

end LeanMultisig.Model.Proofs
