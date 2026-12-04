/-
  LeanMultisig.Program.CoreEntrypoint
  Minimal Squads v4 core entrypoint (~53 KB) without Batch/SpendingLimit/ProgramConfig extensions.
-/
import LeanSVM
import LeanMultisig.Wire.Discriminators
import LeanMultisig.Wire.Errors
import LeanMultisig.Program.ConfigIx
import LeanMultisig.Program.ProposalIx
import LeanMultisig.Program.VaultIx

open LeanSVM
open LeanMultisig.Wire

namespace LeanMultisig.Program.Core

/-- Core-only dispatch (18 Squads v4 core instructions). -/
def entrypoint (input : Ptr) : SolanaM Unit := do
  let (numAccs, a0, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (ix.len ≥ 8) Err.invalidInstructionData
  let disc ← rawLoadU64 ix.ptr
  if disc == Discriminators.ixMultisigCreateV2 then
    SolanaM.require (numAccs ≥ 6) Err.notEnoughAccountKeys
    -- Core build has no `ProgramConfig` instructions and exposes a fee-free `multisig_create_v2` interface.
    ConfigIx.multisigCreateV2 a0 progId ix.ptr ix.len (enforceFee := false)
  else if disc == Discriminators.ixProposalCreate then
    SolanaM.require (numAccs ≥ 5) Err.notEnoughAccountKeys
    ProposalIx.proposalCreate a0 progId ix.ptr ix.len
  else if disc == Discriminators.ixProposalActivate then
    SolanaM.require (numAccs ≥ 3) Err.notEnoughAccountKeys
    SolanaM.require (ix.len == 8) Err.borshIoError
    ProposalIx.proposalActivate a0 progId
  else if disc == Discriminators.ixProposalApprove then
    SolanaM.require (numAccs ≥ 3) Err.notEnoughAccountKeys
    let offEnd ← LeanMultisig.Wire.Borsh.skipOptionString ix.ptr ix.len 8
    SolanaM.require (offEnd == ix.len) Err.borshIoError
    ProposalIx.proposalApprove a0 progId
  else if disc == Discriminators.ixProposalReject then
    SolanaM.require (numAccs ≥ 3) Err.notEnoughAccountKeys
    let offEnd ← LeanMultisig.Wire.Borsh.skipOptionString ix.ptr ix.len 8
    SolanaM.require (offEnd == ix.len) Err.borshIoError
    ProposalIx.proposalReject a0 progId
  else if disc == Discriminators.ixProposalCancel || disc == Discriminators.ixProposalCancelV2 then
    SolanaM.require (numAccs ≥ 3) Err.notEnoughAccountKeys
    let offEnd ← LeanMultisig.Wire.Borsh.skipOptionString ix.ptr ix.len 8
    SolanaM.require (offEnd == ix.len) Err.borshIoError
    ProposalIx.proposalCancel a0 progId
  else if disc == Discriminators.ixConfigTransactionCreate then
    SolanaM.require (numAccs ≥ 5) Err.notEnoughAccountKeys
    ConfigIx.configTransactionCreate a0 progId ix.ptr ix.len
  else if disc == Discriminators.ixConfigTransactionExecute then
    SolanaM.require (numAccs ≥ 4) Err.notEnoughAccountKeys
    SolanaM.require (ix.len == 8) Err.borshIoError
    ConfigIx.configTransactionExecute input a0 progId
  else if disc == Discriminators.ixVaultTransactionCreate then
    SolanaM.require (numAccs ≥ 5) Err.notEnoughAccountKeys
    VaultIx.vaultTransactionCreate a0 progId ix.ptr ix.len
  else if disc == Discriminators.ixVaultTransactionExecute then
    SolanaM.require (numAccs ≥ 4) Err.notEnoughAccountKeys
    SolanaM.require (ix.len == 8) Err.borshIoError
    VaultIx.vaultTransactionExecute input a0 progId
  else if disc == Discriminators.ixConfigTransactionAccountsClose then
    SolanaM.require (numAccs ≥ 5) Err.notEnoughAccountKeys
    SolanaM.require (ix.len == 8) Err.borshIoError
    ConfigIx.configTransactionAccountsClose a0 progId
  else if disc == Discriminators.ixVaultTransactionAccountsClose then
    SolanaM.require (numAccs ≥ 5) Err.notEnoughAccountKeys
    SolanaM.require (ix.len == 8) Err.borshIoError
    VaultIx.vaultTransactionAccountsClose a0 progId
  else if disc == Discriminators.ixMultisigAddMember then
    SolanaM.require (numAccs ≥ 2) Err.notEnoughAccountKeys
    ConfigIx.multisigAddMember input a0 progId ix.ptr ix.len
  else if disc == Discriminators.ixMultisigRemoveMember then
    SolanaM.require (numAccs ≥ 2) Err.notEnoughAccountKeys
    ConfigIx.multisigRemoveMember a0 progId ix.ptr ix.len
  else if disc == Discriminators.ixMultisigChangeThreshold then
    SolanaM.require (numAccs ≥ 2) Err.notEnoughAccountKeys
    ConfigIx.multisigChangeThreshold a0 progId ix.ptr ix.len
  else if disc == Discriminators.ixMultisigSetTimeLock then
    SolanaM.require (numAccs ≥ 2) Err.notEnoughAccountKeys
    ConfigIx.multisigSetTimeLock a0 progId ix.ptr ix.len
  else if disc == Discriminators.ixMultisigSetConfigAuthority then
    SolanaM.require (numAccs ≥ 2) Err.notEnoughAccountKeys
    ConfigIx.multisigSetConfigAuthority a0 progId ix.ptr ix.len
  else if disc == Discriminators.ixMultisigSetRentCollector then
    SolanaM.require (numAccs ≥ 2) Err.notEnoughAccountKeys
    ConfigIx.multisigSetRentCollector a0 progId ix.ptr ix.len
  else
    SolanaM.fail Err.invalidInstructionData

end LeanMultisig.Program.Core
