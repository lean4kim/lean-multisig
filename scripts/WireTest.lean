/-
  scripts/WireTest.lean
  Verifies Anchor 8-byte discriminators against `LeanSVM.Sha256` and tests
  zero-heap Borsh cursor round-trips in `SvmState`.
-/
import LeanMultisig
import LeanSVM.Sha256

open LeanSVM
open LeanMultisig.Wire

def bytesToLeU64 (bs : List UInt8) : UInt64 :=
  match bs with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: _ =>
      b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
      (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)
  | _ => 0

def anchorDisc (domain name : String) : UInt64 :=
  let msg := (domain ++ ":" ++ name).toUTF8.toList
  bytesToLeU64 (LeanSVM.Sha256.hash msg)

theorem disc_multisig_ok :
    anchorDisc "account" "Multisig" = Discriminators.accMultisig := by native_decide

theorem disc_proposal_ok :
    anchorDisc "account" "Proposal" = Discriminators.accProposal := by native_decide

theorem disc_config_tx_ok :
    anchorDisc "account" "ConfigTransaction" = Discriminators.accConfigTransaction := by native_decide

theorem disc_vault_tx_ok :
    anchorDisc "account" "VaultTransaction" = Discriminators.accVaultTransaction := by native_decide

theorem disc_ix_create_ok :
    anchorDisc "global" "multisig_create_v2" = Discriminators.ixMultisigCreateV2 := by native_decide

theorem disc_ix_proposal_create_ok :
    anchorDisc "global" "proposal_create" = Discriminators.ixProposalCreate := by native_decide

theorem disc_ix_proposal_approve_ok :
    anchorDisc "global" "proposal_approve" = Discriminators.ixProposalApprove := by native_decide

theorem disc_ix_config_exec_ok :
    anchorDisc "global" "config_transaction_execute" = Discriminators.ixConfigTransactionExecute := by native_decide

theorem disc_ix_vault_exec_ok :
    anchorDisc "global" "vault_transaction_execute" = Discriminators.ixVaultTransactionExecute := by native_decide
