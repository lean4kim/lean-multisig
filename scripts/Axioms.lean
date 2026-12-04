/-
  scripts/Axioms.lean
  Prints the axiom dependencies of every theorem in `LeanMultisig`.
  Every theorem must depend only on standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`)
  with zero `sorryAx`.
-/
import LeanMultisig

#print axioms LeanMultisig.Model.Proofs.checkInvariant_sound
#print axioms LeanMultisig.Model.Proofs.multisigCreate_valid
#print axioms LeanMultisig.Model.Proofs.cutoff_pos
#print axioms LeanMultisig.Model.Proofs.cutoff_add_threshold
#print axioms LeanMultisig.Model.Proofs.approve_and_reject_cannot_both_reach_quorum
#print axioms LeanMultisig.Model.Proofs.proposalApprove_preserves_disjoint_and_nodup
#print axioms LeanMultisig.Model.Proofs.proposalReject_preserves_disjoint_and_nodup
#print axioms LeanMultisig.Model.Proofs.proposalCreate_requires_initiate_or_vote
#print axioms LeanMultisig.Model.Proofs.proposalActivate_requires_initiate
#print axioms LeanMultisig.Model.Proofs.proposalApprove_requires_vote
#print axioms LeanMultisig.Model.Proofs.proposalReject_requires_vote
#print axioms LeanMultisig.Model.Proofs.proposalCancel_requires_vote
#print axioms LeanMultisig.Model.Proofs.configTransactionExecute_requires_execute
#print axioms LeanMultisig.Model.Proofs.vaultTransactionExecute_requires_execute
#print axioms LeanMultisig.Model.Proofs.proposalApprove_approved_implies_threshold
#print axioms LeanMultisig.Model.Proofs.configTransactionExecute_requires_approved_and_timelock
#print axioms LeanMultisig.Model.Proofs.vaultTransactionExecute_requires_approved_and_timelock
#print axioms LeanMultisig.Model.Proofs.stale_blocks_approve
#print axioms LeanMultisig.Model.Proofs.stale_blocks_reject
#print axioms LeanMultisig.Model.Proofs.stale_blocks_config_execute
#print axioms LeanMultisig.Model.Proofs.approved_vault_execute_allows_stale
#print axioms LeanMultisig.Model.Proofs.terminal_blocks_activate
#print axioms LeanMultisig.Model.Proofs.terminal_blocks_approve
#print axioms LeanMultisig.Model.Proofs.terminal_blocks_reject
#print axioms LeanMultisig.Model.Proofs.terminal_blocks_cancel
#print axioms LeanMultisig.Model.Proofs.terminal_blocks_config_execute
#print axioms LeanMultisig.Model.Proofs.terminal_blocks_vault_execute
#print axioms LeanMultisig.Model.Proofs.configTransactionExecute_preserves_valid
#print axioms LeanMultisig.Model.Proofs.applyConfigAction_consensus_invalidates
#print axioms LeanMultisig.Model.Proofs.setRentCollector_preserves_consensus
#print axioms LeanMultisig.Model.Proofs.controlledConfigAction_requires_authority
#print axioms LeanMultisig.Model.Proofs.controlledConfigAction_preserves_valid
#print axioms LeanMultisig.Model.Proofs.batchAddTransaction_preserves_bound
#print axioms LeanMultisig.Model.Proofs.batchExecuteTransaction_preserves_bound
#print axioms LeanMultisig.Model.Proofs.spendingLimitUse_preserves_bound
#print axioms LeanMultisig.Model.Refinement.wire_initiate_bit
#print axioms LeanMultisig.Model.Refinement.wire_vote_bit
#print axioms LeanMultisig.Model.Refinement.wire_execute_bit
#print axioms LeanMultisig.Model.Refinement.wire_initiate_or_vote_bit
#print axioms LeanMultisig.Model.Refinement.wire_status_terminal_iff
#print axioms LeanMultisig.Model.Refinement.wire_cutoff_eq_model
#print axioms LeanMultisig.Model.Refinement.wireStaticWritable_spec
#print axioms LeanMultisig.Model.Refinement.proposalCreate_init_rel
#print axioms LeanMultisig.Model.Refinement.proposalStateRel_approved_iff
#print axioms LeanMultisig.Model.Refinement.cpiAccountBound_sound
#print axioms LeanMultisig.Program.Verify.borsh_readU8_pure
#print axioms LeanMultisig.Program.Verify.borsh_readU32_pure
#print axioms LeanMultisig.Program.Verify.borsh_readU64_pure
#print axioms LeanMultisig.Program.Verify.borsh_readOptionPubkey_pure
#print axioms LeanMultisig.Program.Verify.borsh_readBool_pure
#print axioms LeanMultisig.Program.Verify.borsh_skipOptionString_pure
#print axioms LeanMultisig.Program.Verify.isZero32_pure
#print axioms LeanMultisig.Program.Verify.borsh_readU8_spec
#print axioms LeanMultisig.Program.Verify.borsh_readU32_spec
#print axioms LeanMultisig.Program.Verify.borsh_readU64_spec
#print axioms LeanMultisig.Program.Verify.borsh_readBool_spec
#print axioms LeanMultisig.Program.Verify.borsh_skipOptionString_spec
#print axioms LeanMultisig.Program.Verify.core_entrypoint_requires_8_bytes
#print axioms LeanMultisig.Program.Verify.full_entrypoint_requires_8_bytes
#print axioms LeanMultisig.Program.Verify.proposalActivate_requires_accounts
#print axioms LeanMultisig.Geppetto.Verify.multisig_validate_requires_owner
#print axioms LeanMultisig.Geppetto.Verify.proposal_validate_requires_owner
#print axioms LeanMultisig.Geppetto.Verify.core_entrypoint_rejects_short_ix
#print axioms LeanMultisig.Geppetto.Verify.core_entrypoint_requires_8_bytes
#print axioms LeanMultisig.Geppetto.Verify.multisig_header_size_eq
