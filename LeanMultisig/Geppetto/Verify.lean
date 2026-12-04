/-
  LeanMultisig.Geppetto.Verify
  Formal security theorems for the Geppetto-ported Squads v4 core.
-/
import LeanSVM
import Geppetto
import LeanMultisig.Geppetto.Accounts
import LeanMultisig.Geppetto.CoreEntrypoint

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

end LeanMultisig.Geppetto.Verify
