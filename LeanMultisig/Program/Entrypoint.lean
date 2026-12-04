/-
  LeanMultisig.Program.Entrypoint
  Squads v4 wire-compatible entrypoint compiled to Solana sBPF v3 via `lean-svm`.
-/
import LeanSVM
import LeanMultisig.Wire.Discriminators
import LeanMultisig.Wire.Errors
import LeanMultisig.Program.ConfigIx
import LeanMultisig.Program.ProposalIx
import LeanMultisig.Program.VaultIx
import LeanMultisig.Program.ProgramConfigIx
import LeanMultisig.Program.BatchIx
import LeanMultisig.Program.SpendingLimitIx
import LeanMultisig.Program.TransactionBufferIx

open LeanSVM
open LeanMultisig.Wire

namespace LeanMultisig.Program

/-- Dispatch incoming Anchor 8-byte instruction discriminator with a parameterized `ProgramConfig` initializer. -/
def entrypointWithInit (initW0 initW1 initW2 initW3 : UInt64) (input : Ptr) : SolanaM Unit := do
  let (numAccs, a0, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (ix.len ≥ 8) Err.invalidInstructionData
  let disc ← rawLoadU64 ix.ptr
  if disc == Discriminators.ixMultisigCreateV2 then
    SolanaM.require (numAccs ≥ 6) Err.notEnoughAccountKeys
    ConfigIx.multisigCreateV2 a0 progId ix.ptr ix.len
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
  else if disc == Discriminators.ixProgramConfigInit then
    SolanaM.require (numAccs ≥ 3) Err.notEnoughAccountKeys
    ProgramConfigIx.programConfigInitWithKey initW0 initW1 initW2 initW3 a0 progId ix.ptr ix.len
  else if disc == Discriminators.ixProgramConfigSetAuthority then
    SolanaM.require (numAccs ≥ 2) Err.notEnoughAccountKeys
    ProgramConfigIx.programConfigSetAuthority a0 progId ix.ptr ix.len
  else if disc == Discriminators.ixProgramConfigSetCreationFee then
    SolanaM.require (numAccs ≥ 2) Err.notEnoughAccountKeys
    ProgramConfigIx.programConfigSetCreationFee a0 progId ix.ptr ix.len
  else if disc == Discriminators.ixProgramConfigSetTreasury then
    SolanaM.require (numAccs ≥ 2) Err.notEnoughAccountKeys
    ProgramConfigIx.programConfigSetTreasury a0 progId ix.ptr ix.len
  else if disc == Discriminators.ixBatchCreate then
    SolanaM.require (numAccs ≥ 5) Err.notEnoughAccountKeys
    BatchIx.batchCreate a0 progId ix.ptr ix.len
  else if disc == Discriminators.ixBatchAddTransaction then
    SolanaM.require (numAccs ≥ 7) Err.notEnoughAccountKeys
    BatchIx.batchAddTransaction a0 progId ix.ptr ix.len
  else if disc == Discriminators.ixBatchExecuteTransaction then
    SolanaM.require (numAccs ≥ 5) Err.notEnoughAccountKeys
    SolanaM.require (ix.len == 8) Err.borshIoError
    BatchIx.batchExecuteTransaction input a0 progId
  else if disc == Discriminators.ixVaultBatchTxAccountClose then
    SolanaM.require (numAccs ≥ 6) Err.notEnoughAccountKeys
    SolanaM.require (ix.len == 8) Err.borshIoError
    BatchIx.vaultBatchTransactionAccountClose a0 progId
  else if disc == Discriminators.ixBatchAccountsClose then
    SolanaM.require (numAccs ≥ 5) Err.notEnoughAccountKeys
    SolanaM.require (ix.len == 8) Err.borshIoError
    BatchIx.batchAccountsClose a0 progId
  else if disc == Discriminators.ixMultisigAddSpendingLimit then
    SolanaM.require (numAccs ≥ 5) Err.notEnoughAccountKeys
    SpendingLimitIx.multisigAddSpendingLimit a0 progId ix.ptr ix.len
  else if disc == Discriminators.ixMultisigRemoveSpendingLimit then
    SolanaM.require (numAccs ≥ 4) Err.notEnoughAccountKeys
    let offEnd ← LeanMultisig.Wire.Borsh.skipOptionString ix.ptr ix.len 8
    SolanaM.require (offEnd == ix.len) Err.borshIoError
    SpendingLimitIx.multisigRemoveSpendingLimit a0 progId
  else if disc == Discriminators.ixSpendingLimitUse then
    SolanaM.require (numAccs ≥ 5) Err.notEnoughAccountKeys
    SpendingLimitIx.spendingLimitUse input a0 progId ix.ptr ix.len
  else if disc == Discriminators.ixTransactionBufferCreate then
    SolanaM.require (numAccs ≥ 5) Err.notEnoughAccountKeys
    TransactionBufferIx.transactionBufferCreate a0 progId ix.ptr ix.len
  else if disc == Discriminators.ixTransactionBufferExtend then
    SolanaM.require (numAccs ≥ 3) Err.notEnoughAccountKeys
    TransactionBufferIx.transactionBufferExtend a0 progId ix.ptr ix.len
  else if disc == Discriminators.ixTransactionBufferClose then
    SolanaM.require (numAccs ≥ 3) Err.notEnoughAccountKeys
    SolanaM.require (ix.len == 8) Err.borshIoError
    TransactionBufferIx.transactionBufferClose a0 progId
  else if disc == Discriminators.ixVaultTxCreateFromBuffer then
    SolanaM.require (numAccs ≥ 7) Err.notEnoughAccountKeys
    TransactionBufferIx.vaultTransactionCreateFromBuffer a0 progId ix.ptr ix.len
  else
    SolanaM.fail Err.invalidInstructionData

/-- Dev/test entrypoint using the checked-in test initializer (`GmaDrppBC7P5ARKV8g3djiwP89vz1jLK23V2GBjuAEGB`).
    Production deployments must use `make release PROGRAM_CONFIG_INIT_KEY=<pubkey>`. -/
def entrypoint (input : Ptr) : SolanaM Unit :=
  entrypointWithInit
    ProgramConfigIx.testInitKeyW0
    ProgramConfigIx.testInitKeyW1
    ProgramConfigIx.testInitKeyW2
    ProgramConfigIx.testInitKeyW3
    input

end LeanMultisig.Program
