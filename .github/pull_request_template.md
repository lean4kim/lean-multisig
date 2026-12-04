## Instruction Security Checklist

For every new or modified instruction handler, verify:

- [ ] **Authorizing signer**: Which signer authorizes this action, and how is its relationship to the multisig/config/spending-limit verified?
- [ ] **Mutable accounts**: Which accounts are writable, and how are their owner, discriminator, canonical PDA, and multisig linkage checked?
- [ ] **Forwarded signer privileges**: Which PDA signer seeds are constructed (must be inside `LeanMultisig/Effects/`), and are all resolved CPI targets and static keys verified?
- [ ] **Repeat / stale / failure behavior**: What happens on replay, stale proposal (`tx_index ≤ stale_transaction_index`), uninitialized or already-initialized target accounts, and non-`0`/`1` or trailing Borsh bytes?
- [ ] **Verification**: `make check-effects-boundary`, `make spec proofs` (zero `sorryAx`), `make test test-geppetto test-core`, `make test-ts`, and `make diff-fuzz` all pass.
