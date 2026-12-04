/-
  LeanMultisig.Geppetto.CoreEntrypoint
  Squads v4 core entrypoint ported onto Geppetto (`lazyHeader`, `splitTag8`, `Geppetto.require`).
-/
import LeanSVM
import Geppetto
import LeanMultisig.Wire.Discriminators
import LeanMultisig.Wire.Errors
import LeanMultisig.Wire.Borsh
import LeanMultisig.Program.ConfigIx
import LeanMultisig.Program.ProposalIx
import LeanMultisig.Program.VaultIx

open LeanSVM
open Geppetto
open LeanMultisig.Wire
open LeanMultisig.Program

namespace LeanMultisig.Geppetto.Core

/-- Core-only dispatch (18 Squads v4 core instructions) via Geppetto.Entrypoint. -/
def entrypoint (input : Ptr) : SolanaM Unit := do
  let (numAccs, a0, ixPtr, ixLen, progId) ← Geppetto.Entrypoint.lazyHeader input
  let (disc, _payloadPtr, _payloadLen) ← Geppetto.Entrypoint.splitTag8 ixPtr ixLen
  if disc == Discriminators.ixMultisigCreateV2 then
    Geppetto.require (numAccs ≥ 6) ProgramError.notEnoughAccountKeys
    ConfigIx.multisigCreateV2 a0 progId ixPtr ixLen (enforceFee := false)
  else if disc == Discriminators.ixProposalCreate then
    Geppetto.require (numAccs ≥ 5) ProgramError.notEnoughAccountKeys
    ProposalIx.proposalCreate a0 progId ixPtr ixLen
  else if disc == Discriminators.ixProposalActivate then
    Geppetto.require (numAccs ≥ 3) ProgramError.notEnoughAccountKeys
    Geppetto.require (ixLen == 8) LeanSVM.Err.borshIoError
    ProposalIx.proposalActivate a0 progId
  else if disc == Discriminators.ixProposalApprove then
    Geppetto.require (numAccs ≥ 3) ProgramError.notEnoughAccountKeys
    let offEnd ← LeanMultisig.Wire.Borsh.skipOptionString ixPtr ixLen 8
    Geppetto.require (offEnd == ixLen) LeanSVM.Err.borshIoError
    ProposalIx.proposalApprove a0 progId
  else if disc == Discriminators.ixProposalReject then
    Geppetto.require (numAccs ≥ 3) ProgramError.notEnoughAccountKeys
    let offEnd ← LeanMultisig.Wire.Borsh.skipOptionString ixPtr ixLen 8
    Geppetto.require (offEnd == ixLen) LeanSVM.Err.borshIoError
    ProposalIx.proposalReject a0 progId
  else if disc == Discriminators.ixProposalCancel || disc == Discriminators.ixProposalCancelV2 then
    Geppetto.require (numAccs ≥ 3) ProgramError.notEnoughAccountKeys
    let offEnd ← LeanMultisig.Wire.Borsh.skipOptionString ixPtr ixLen 8
    Geppetto.require (offEnd == ixLen) LeanSVM.Err.borshIoError
    ProposalIx.proposalCancel a0 progId
  else if disc == Discriminators.ixConfigTransactionCreate then
    Geppetto.require (numAccs ≥ 5) ProgramError.notEnoughAccountKeys
    ConfigIx.configTransactionCreate a0 progId ixPtr ixLen
  else if disc == Discriminators.ixConfigTransactionExecute then
    Geppetto.require (numAccs ≥ 4) ProgramError.notEnoughAccountKeys
    Geppetto.require (ixLen == 8) LeanSVM.Err.borshIoError
    ConfigIx.configTransactionExecute input a0 progId
  else if disc == Discriminators.ixVaultTransactionCreate then
    Geppetto.require (numAccs ≥ 5) ProgramError.notEnoughAccountKeys
    VaultIx.vaultTransactionCreate a0 progId ixPtr ixLen
  else if disc == Discriminators.ixVaultTransactionExecute then
    Geppetto.require (numAccs ≥ 4) ProgramError.notEnoughAccountKeys
    Geppetto.require (ixLen == 8) LeanSVM.Err.borshIoError
    VaultIx.vaultTransactionExecute input a0 progId
  else if disc == Discriminators.ixConfigTransactionAccountsClose then
    Geppetto.require (numAccs ≥ 5) ProgramError.notEnoughAccountKeys
    Geppetto.require (ixLen == 8) LeanSVM.Err.borshIoError
    ConfigIx.configTransactionAccountsClose a0 progId
  else if disc == Discriminators.ixVaultTransactionAccountsClose then
    Geppetto.require (numAccs ≥ 5) ProgramError.notEnoughAccountKeys
    Geppetto.require (ixLen == 8) LeanSVM.Err.borshIoError
    VaultIx.vaultTransactionAccountsClose a0 progId
  else if disc == Discriminators.ixMultisigAddMember then
    Geppetto.require (numAccs ≥ 2) ProgramError.notEnoughAccountKeys
    ConfigIx.multisigAddMember input a0 progId ixPtr ixLen
  else if disc == Discriminators.ixMultisigRemoveMember then
    Geppetto.require (numAccs ≥ 2) ProgramError.notEnoughAccountKeys
    ConfigIx.multisigRemoveMember a0 progId ixPtr ixLen
  else if disc == Discriminators.ixMultisigChangeThreshold then
    Geppetto.require (numAccs ≥ 2) ProgramError.notEnoughAccountKeys
    ConfigIx.multisigChangeThreshold a0 progId ixPtr ixLen
  else if disc == Discriminators.ixMultisigSetTimeLock then
    Geppetto.require (numAccs ≥ 2) ProgramError.notEnoughAccountKeys
    ConfigIx.multisigSetTimeLock a0 progId ixPtr ixLen
  else if disc == Discriminators.ixMultisigSetConfigAuthority then
    Geppetto.require (numAccs ≥ 2) ProgramError.notEnoughAccountKeys
    ConfigIx.multisigSetConfigAuthority a0 progId ixPtr ixLen
  else if disc == Discriminators.ixMultisigSetRentCollector then
    Geppetto.require (numAccs ≥ 2) ProgramError.notEnoughAccountKeys
    ConfigIx.multisigSetRentCollector a0 progId ixPtr ixLen
  else
    Geppetto.fail ProgramError.invalidInstructionData

end LeanMultisig.Geppetto.Core
