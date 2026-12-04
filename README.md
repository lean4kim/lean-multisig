# `lean-multisig`

Formally verified, zero-heap Solana multisig written in **Lean 4**, compiled directly to sBPF v3 bytecode via [`aeyakovenko/lean-svm`](https://github.com/aeyakovenko/lean-svm), and wire-compatible as a drop-in replacement for [`Squads-Protocol/v4`](https://github.com/Squads-Protocol/v4) (`@sqds/multisig`, `SQDS4ep65T869zMMBKyuUq6aD6EgTu8psMjkvj52pCf`).

## Build Targets

| Target | Output | ELF Size | Heap Alloc | Scope |
| --- | --- | --- | --- | --- |
| `make` | `build/lean_multisig.so` | ~101.8 KB | `0` bytes | Full Squads v4 drop-in (34 instructions) |
| `make core` | `build/lean_multisig_core.so` | ~59.1 KB | `0` bytes | Minimal core multisig (18 instructions) |

*(Reference `Squads-Protocol/v4` mainnet program binary: `1,470,416` bytes.)*

## Quick Commands

- `make` — build `build/lean_multisig.so` via `lean-svm` and print its SHA-256 hash.
- `make core` — build minimal `build/lean_multisig_core.so` (`LeanMultisig.Program.CoreEntrypoint`).
- `make spec` — typecheck the Lean 4 model, proofs, and sBPF program modules (`LeanMultisig`).
- `make proofs` — print axiom dependencies for all 42 theorems in `LeanMultisig.Model.{Proofs,Refinement}` (verifying zero `sorryAx`).
- `make test` — run the Rust `LiteSVM` compatibility suite (`tests/src/main.rs`).
- `make test-ts` — run the TypeScript `@sqds/multisig` SDK drop-in suite (`tests/ts/dropin.test.ts`).
- `make diff-fuzz` — run the 260-step differential fuzzer comparing `LeanMultisig.Model.StateMachine` (`scripts/DiffOracle.lean`) 1:1 against `build/lean_multisig.so` (`tests/src/bin/diff_fuzz.rs`).
- `scripts/localnet-smoke.sh` — boot `solana-test-validator` with `lean_multisig.so` loaded at `SQDS4ep65T869zMMBKyuUq6aD6EgTu8psMjkvj52pCf` (requires Solana CLI).

## Architecture

- **Formal Model, Refinement & Proofs (`LeanMultisig/Model/`):**
  - `Types.lean`, `StateMachine.lean`, `Proofs.lean`, `Refinement.lean` — pure executable state machine + 42 zero-`sorry` theorems covering quorum disjointness, permission gating, timelock, staleness, terminal-state immutability, config invariants, controlled multisig, `Batch`, `SpendingLimit`, and wire/bitmask/CPI writability refinement.
- **Wire Layer (`LeanMultisig/Wire/`):**
  - `Discriminators.lean`, `Errors.lean`, `Seeds.lean`, `Borsh.lean` — Anchor 8-byte discriminators, Squads v4 `Custom(6000..6044)` error codes, and zero-heap SHA-256 PDA verification.
- **On-Chain Core (`LeanMultisig/Program/`):**
  - `Accounts.lean`, `Helpers.lean`, `ConfigIx.lean`, `ProposalIx.lean`, `VaultIx.lean`, `CoreEntrypoint.lean` — autonomous & controlled multisig management, proposals (`Draft`/`Active`/`Rejected`/`Approved`/`Executed`/`Cancelled`), `ProtectedAccount (6029)` checks, rent reclamation (`*_accounts_close`), ephemeral signer PDAs (`<= 4`), and Address Lookup Table (LUT) resolution.
- **Modular Extensions (`LeanMultisig/Program/`):**
  - `ProgramConfigIx.lean` — `program_config_init`, `program_config_set_authority`, `program_config_set_multisig_creation_fee`, `program_config_set_treasury`.
  - `BatchIx.lean` — `batch_create`, `batch_add_transaction`, `batch_execute_transaction`, `vault_batch_transaction_account_close`, `batch_accounts_close`.
  - `SpendingLimitIx.lean` — `multisig_add_spending_limit`, `multisig_remove_spending_limit`, `spending_limit_use` (SOL & SPL Token / Token-2022 `TransferChecked`).
  - `TransactionBufferIx.lean` — `transaction_buffer_create`, `transaction_buffer_extend`, `transaction_buffer_close`, `vault_transaction_create_from_buffer`.
  - `Entrypoint.lean` — full drop-in dispatch combining core + all extensions (including autonomous `ConfigAction::{Add,Remove}SpendingLimit`).

## Release, Upgrade & CI Policy

- **Production `ProgramConfig` Initializer**: `make` builds the dev/test ELF using the test fixture initializer (`GmaDrppBC7P5ARKV8g3djiwP89vz1jLK23V2GBjuAEGB`). Production deployments **must** build via `make release PROGRAM_CONFIG_INIT_KEY=<operator-pubkey>` (which rejects the test fixture key and produces `build/lean_multisig_release.so`). Verify any operator-key release ELF rejects the dev/test key via `make verify-release-rejects-dev-key` (no operator private key required); `make test-release` is reserved for the fixture-keyed test artifact (`CJfRUQxyonG6B5mnztsNUqxknbFT89DJdrdrzV9F96mU`).
- **In-Place Upgrade / Legacy Pending Transactions**: `Effects.VaultExec.executeApprovedMessage` derives vault and ephemeral PDA signer keys directly from stored account bumps (`VaultTxAcc.offVaultBump` / `VaultTxAcc.offEphemBumps`). Before upgrading an existing pre-hardening deployment in-place, execute, cancel, or close all legacy pending `VaultTransaction` and `Batch` accounts; any pre-hardening pending transaction with a mismatched stored bump will fail execution and must be recreated after upgrade.
- **Geppetto Sibling Dependency**: `lakefile.toml` references `../geppetto` (local workspace checkout at `02dbb3527fba1dcd5b2413ed01041ea923c29fff`). In CI (`.github/workflows/ci.yml`), set repository variable `GEPPETTO_REPO` (or provide `../geppetto` in the runner workspace) so the workflow checks out `02dbb3527fba1dcd5b2413ed01041ea923c29fff` before building.
