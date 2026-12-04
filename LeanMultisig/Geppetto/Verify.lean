/-
  LeanMultisig.Geppetto.Verify
  Formal security theorems for the Geppetto-ported Squads v4 core.
-/
import LeanSVM
import Geppetto
import LeanMultisig.Geppetto.Accounts
import LeanMultisig.Geppetto.CoreEntrypoint
import LeanMultisig.Program.Verify

open LeanSVM
open LeanSVM.Verify
open Geppetto
open Geppetto.Verify

namespace LeanMultisig.Geppetto.Verify

/-- `MultisigAcc.validateAndBumpOff` only succeeds if `acc` is owned by `progId`. -/
theorem multisig_validate_requires_owner (acc : AccountView) (progId : Ptr)
    (bumpOff : UInt64) (s s' : SvmState)
    (h : LeanMultisig.Geppetto.Accounts.MultisigAcc.validateAndBumpOff acc progId s = .ok bumpOff s') :
    readPubkey s (acc + ABI.accOwnerOffset) = readPubkey s progId := by
  unfold LeanMultisig.Geppetto.Accounts.MultisigAcc.validateAndBumpOff at h
  dsimp only [Bind.bind, SolanaM.bind] at h
  cases ho : Geppetto.AccountView.requireOwner acc progId LeanMultisig.Wire.Errors.illegalAccountOwner s with
  | err _ _ => rw [ho] at h; cases h
  | ok _ so =>
    exact (Geppetto.Verify.requireOwner_ok_iff acc progId _ s so).mp ho |>.2

/-- `LeanMultisig.Geppetto.Core.entrypoint` rejects any instruction shorter than 8 bytes. -/
theorem core_entrypoint_rejects_short_ix (input : Ptr) (s s1 : SvmState)
    (numAccs : UInt64) (a0 ixPtr ixLen progId : Ptr)
    (hHdr : Geppetto.Entrypoint.lazyHeader input s = .ok (numAccs, a0, ixPtr, ixLen, progId) s1)
    (hShort : ixLen < 8) :
    ∃ code s', LeanMultisig.Geppetto.Core.entrypoint input s = .err code s' := by
  unfold LeanMultisig.Geppetto.Core.entrypoint
  simp only [Bind.bind, SolanaM.bind]
  rw [hHdr]
  dsimp only [Geppetto.Entrypoint.splitTag8, SolanaM.bind, SolanaM.require]
  have hf : decide (ixLen ≥ 8) = false := decide_eq_false (fun hge => by
    have hlt := UInt64.lt_iff_toNat_lt.mp hShort
    have hle := UInt64.le_iff_toNat_le.mp hge
    omega)
  rw [hf]
  exact ⟨Geppetto.ProgramError.invalidInstructionData, s1, rfl⟩

/-- `MultisigHeader.SIZE` matches Squads v4 fixed header length (95 bytes before optional rent_collector). -/
theorem multisig_header_size_eq :
    LeanMultisig.Geppetto.Accounts.MultisigAcc.MultisigHeader.SIZE = 95 := rfl

/-- `ProposalAcc.validateAndBumpOff` only succeeds if `acc` is owned by `progId`. -/
theorem proposal_validate_requires_owner (acc : AccountView) (msKeyPtr progId : Ptr)
    (bumpOff : UInt64) (s s' : SvmState)
    (h : LeanMultisig.Geppetto.Accounts.ProposalAcc.validateAndBumpOff acc msKeyPtr progId s = .ok bumpOff s') :
    readPubkey s (acc + ABI.accOwnerOffset) = readPubkey s progId := by
  unfold LeanMultisig.Geppetto.Accounts.ProposalAcc.validateAndBumpOff at h
  dsimp only [Bind.bind, SolanaM.bind] at h
  cases ho : Geppetto.AccountView.requireOwner acc progId LeanMultisig.Wire.Errors.illegalAccountOwner s with
  | err _ _ => rw [ho] at h; cases h
  | ok _ so =>
    exact (Geppetto.Verify.requireOwner_ok_iff acc progId _ s so).mp ho |>.2

/-- `LeanMultisig.Geppetto.Core.entrypoint` succeeds only if `ixLen ≥ 8`
    (assuming `lazyHeader` succeeds). -/
theorem core_entrypoint_requires_8_bytes (input : Ptr) (s s1 s' : SvmState)
    (numAccs : UInt64) (a0 ixPtr ixLen progId : Ptr)
    (hHdr : Geppetto.Entrypoint.lazyHeader input s = .ok (numAccs, a0, ixPtr, ixLen, progId) s1)
    (h : LeanMultisig.Geppetto.Core.entrypoint input s = .ok () s') :
    8 ≤ ixLen := by
  by_cases hge : 8 ≤ ixLen
  · exact hge
  · have hlt : ixLen < 8 := UInt64.lt_iff_toNat_lt.mpr (by
      have hle := mt UInt64.le_iff_toNat_le.mpr hge
      omega)
    rcases core_entrypoint_rejects_short_ix input s s1 numAccs a0 ixPtr ixLen progId hHdr hlt with
      ⟨code, sErr, herr⟩
    rw [herr] at h
    cases h

/-- `LeanMultisig.Geppetto.Core.entrypoint` dispatched to `ixMultisigCreateV2`
    enforces `LeanMultisig.Program.Verify.multisigCreateV2_requires_uninit`
    (after `lazyHeader` and `splitTag8` succeed). -/
theorem core_entrypoint_multisigCreateV2_requires_uninit
    (input : Ptr) (s s1 s2 s' : SvmState)
    (numAccs : UInt64) (a0 ixPtr ixLen progId : Ptr)
    (disc payloadPtr payloadLen : UInt64)
    (hHdr : Geppetto.Entrypoint.lazyHeader input s = .ok (numAccs, a0, ixPtr, ixLen, progId) s1)
    (hTag : Geppetto.Entrypoint.splitTag8 ixPtr ixLen s1 = .ok (disc, payloadPtr, payloadLen) s2)
    (hDisc : disc = LeanMultisig.Wire.Discriminators.ixMultisigCreateV2)
    (h : LeanMultisig.Geppetto.Core.entrypoint input s = .ok () s') :
    ∃ sReq,
      Geppetto.require (numAccs ≥ 6) ProgramError.notEnoughAccountKeys s2 = .ok PUnit.unit sReq ∧
      LeanMultisig.Program.ConfigIx.multisigCreateV2 a0 progId ixPtr ixLen (enforceFee := false) sReq = .ok () s' := by
  unfold LeanMultisig.Geppetto.Core.entrypoint at h
  dsimp only [Bind.bind, SolanaM.bind] at h
  rw [hHdr] at h
  dsimp only at h
  rw [hTag] at h
  dsimp only at h
  have hd : (disc == LeanMultisig.Wire.Discriminators.ixMultisigCreateV2) = true := by
    simp [hDisc]
  simp only [hd, ↓reduceIte] at h
  dsimp only [Bind.bind, SolanaM.bind] at h
  cases hReq : Geppetto.require (numAccs ≥ 6) ProgramError.notEnoughAccountKeys s2 with
  | err _ _ => rw [hReq] at h; cases h
  | ok u sReq =>
    cases u
    rw [hReq] at h
    exact ⟨sReq, rfl, h⟩

/-- `LeanMultisig.Geppetto.Core.entrypoint` dispatched to `ixProposalActivate`
    reaches `ProposalIx.proposalActivate` (and thus enforces
    `LeanMultisig.Program.Verify.proposalActivate_enforces_draft_nonstale_and_activates`). -/
theorem core_entrypoint_proposalActivate_enforces_handler
    (input : Ptr) (s s1 s2 s' : SvmState)
    (numAccs : UInt64) (a0 ixPtr ixLen progId : Ptr)
    (disc payloadPtr payloadLen : UInt64)
    (hHdr : Geppetto.Entrypoint.lazyHeader input s = .ok (numAccs, a0, ixPtr, ixLen, progId) s1)
    (hTag : Geppetto.Entrypoint.splitTag8 ixPtr ixLen s1 = .ok (disc, payloadPtr, payloadLen) s2)
    (hDisc : disc = LeanMultisig.Wire.Discriminators.ixProposalActivate)
    (h : LeanMultisig.Geppetto.Core.entrypoint input s = .ok () s') :
    ∃ sReq1 sReq2,
      Geppetto.require (numAccs ≥ 3) ProgramError.notEnoughAccountKeys s2 = .ok PUnit.unit sReq1 ∧
      Geppetto.require (ixLen == 8) LeanSVM.Err.borshIoError sReq1 = .ok PUnit.unit sReq2 ∧
      LeanMultisig.Program.ProposalIx.proposalActivate a0 progId sReq2 = .ok () s' := by
  unfold LeanMultisig.Geppetto.Core.entrypoint at h
  dsimp only [Bind.bind, SolanaM.bind] at h
  rw [hHdr] at h
  dsimp only at h
  rw [hTag] at h
  dsimp only at h
  have hd1 : (disc == LeanMultisig.Wire.Discriminators.ixMultisigCreateV2) = false := by
    rw [hDisc]; decide
  have hd2 : (disc == LeanMultisig.Wire.Discriminators.ixProposalCreate) = false := by
    rw [hDisc]; decide
  have hd3 : (disc == LeanMultisig.Wire.Discriminators.ixProposalActivate) = true := by
    simp [hDisc]
  simp only [hd1, hd2, hd3, Bool.false_eq_true, ↓reduceIte] at h
  dsimp only [Bind.bind, SolanaM.bind] at h
  cases hReq1 : Geppetto.require (numAccs ≥ 3) ProgramError.notEnoughAccountKeys s2 with
  | err _ _ => rw [hReq1] at h; cases h
  | ok u1 sReq1 =>
    cases u1
    rw [hReq1] at h
    dsimp only at h
    cases hReq2 : Geppetto.require (ixLen == 8) LeanSVM.Err.borshIoError sReq1 with
    | err _ _ => rw [hReq2] at h; cases h
    | ok u2 sReq2 =>
      cases u2
      rw [hReq2] at h
      exact ⟨sReq1, sReq2, rfl, hReq2, h⟩

end LeanMultisig.Geppetto.Verify
