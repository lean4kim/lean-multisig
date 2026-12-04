# `lean-multisig`

Formally verified, zero-heap Solana multisig written in **Lean 4**, compiled directly to sBPF bytecode via [`aeyakovenko/lean-svm`](https://github.com/aeyakovenko/lean-svm), and designed to be wire-compatible with [`Squads-Protocol/v4`](https://github.com/Squads-Protocol/v4) (`@sqds/multisig`).

## Quick Commands

- `make` — build `build/lean_multisig.so` via `lean-svm` and print its SHA-256 hash.
- `make spec` — typecheck the Lean 4 model and proofs (`LeanMultisig`).
- `make proofs` — print axioms for every theorem (verifying zero `sorryAx`).
