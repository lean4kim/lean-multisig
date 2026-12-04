# `lean-multisig`

Formally verified, zero-heap Solana multisig written in **Lean 4**, compiled directly to sBPF v3 bytecode via [`aeyakovenko/lean-svm`](https://github.com/aeyakovenko/lean-svm), and wire-compatible as a drop-in replacement for [`Squads-Protocol/v4`](https://github.com/Squads-Protocol/v4) (`@sqds/multisig`, `SQDS4ep65T869zMMBKyuUq6aD6EgTu8psMjkvj52pCf`).

## Build Targets

| Target | Output | ELF Size | Heap Alloc | Scope |
| --- | --- | --- | --- | --- |
| `make` | `build/lean_multisig.so` | ~88.5 KB | `0` bytes | Full Squads v4 drop-in (30 instructions) |
| `make core` | `build/lean_multisig_core.so` | ~59.1 KB | `0` bytes | Minimal core multisig (18 instructions) |

*(Reference `Squads-Protocol/v4` mainnet program binary: `1,470,416` bytes.)*

## Quick Commands

- `make` — build `build/lean_multisig.so` via `lean-svm` and print its SHA-256 hash.
- `make core` — build minimal `build/lean_multisig_core.so` (`LeanMultisig.Program.CoreEntrypoint`).
- `make spec` — typecheck the Lean 4 model, proofs, and sBPF program modules (`LeanMultisig`).
- `make proofs` — print axiom dependencies for all 35 theorems in `LeanMultisig.Model.Proofs` (verifying zero `sorryAx`).
- `make test` — run the Rust `LiteSVM` compatibility suite (`tests/src/main.rs`).
- `make test-ts` — run the TypeScript `@sqds/multisig` SDK drop-in suite (`tests/ts/dropin.test.ts`).
- `make diff-fuzz` — run the 200-step differential fuzzer comparing `LeanMultisig.Model.StateMachine` (`scripts/DiffOracle.lean`) 1:1 against `build/lean_multisig.so` (`tests/src/bin/diff_fuzz.rs`).

## Architecture

- **Formal Model & Proofs (`LeanMultisig/Model/`):**
  - `Types.lean`, `StateMachine.lean`, `Proofs.lean` — pure executable state machine + 35 zero-`sorry` theorems covering quorum disjointness, permission gating, timelock, staleness, terminal-state immutability, config invariants, controlled multisig, `Batch`, and `SpendingLimit` bounds.
- **Wire Layer (`LeanMultisig/Wire/`):**
  - `Discriminators.lean`, `Errors.lean`, `Seeds.lean`, `Borsh.lean` — Anchor 8-byte discriminators, Squads v4 `Custom(6000..6044)` error codes, and zero-heap SHA-256 PDA verification.
- **On-Chain Core (`LeanMultisig/Program/`):**
  - `Accounts.lean`, `Helpers.lean`, `ConfigIx.lean`, `ProposalIx.lean`, `VaultIx.lean`, `CoreEntrypoint.lean` — autonomous & controlled multisig management, proposals (`Draft`/`Active`/`Rejected`/`Approved`/`Executed`/`Cancelled`), `ProtectedAccount (6029)` checks, rent reclamation (`*_accounts_close`), ephemeral signer PDAs (`<= 4`), and Address Lookup Table (LUT) resolution.
- **Modular Extensions (`LeanMultisig/Program/`):**
  - `ProgramConfigIx.lean` — `program_config_init`, `program_config_set_authority`, `program_config_set_multisig_creation_fee`, `program_config_set_treasury`.
  - `BatchIx.lean` — `batch_create`, `batch_add_transaction`, `batch_execute_transaction`, `vault_batch_transaction_account_close`, `batch_accounts_close`.
  - `SpendingLimitIx.lean` — `multisig_add_spending_limit`, `multisig_remove_spending_limit`, `spending_limit_use` (SOL & SPL Token / Token-2022 `TransferChecked`).
  - `Entrypoint.lean` — full drop-in dispatch combining core + all extensions.
