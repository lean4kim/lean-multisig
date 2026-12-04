LAKE ?= $(HOME)/.elan/bin/lake

build/lean_multisig.so: LeanMultisig.lean LeanMultisig/*/*.lean lakefile.toml lean-toolchain
	$(LAKE) build
	mkdir -p build
	$(LAKE) exe lean-svm build LeanMultisig.Program.Entrypoint LeanMultisig.Program.entrypoint -o build/lean_multisig.so
	shasum -a 256 build/lean_multisig.so

core: LeanMultisig.lean LeanMultisig/*/*.lean lakefile.toml lean-toolchain
	$(LAKE) build
	mkdir -p build
	$(LAKE) exe lean-svm build LeanMultisig.Program.CoreEntrypoint LeanMultisig.Program.Core.entrypoint -o build/lean_multisig_core.so
	shasum -a 256 build/lean_multisig_core.so

geppetto-core: LeanMultisig.lean LeanMultisig/*/*.lean lakefile.toml lean-toolchain
	$(LAKE) build
	mkdir -p build
	$(LAKE) exe lean-svm build LeanMultisig.Geppetto.CoreEntrypoint LeanMultisig.Geppetto.Core.entrypoint -o build/lean_multisig_geppetto.so
	shasum -a 256 build/lean_multisig_geppetto.so

spec:
	$(LAKE) build LeanMultisig

test: build/lean_multisig.so
	cargo run --release --manifest-path tests/Cargo.toml --bin lean-multisig-tests

test-geppetto: build/lean_multisig_geppetto.so
	LEAN_MULTISIG_SO=build/lean_multisig_geppetto.so cargo run --release --manifest-path tests/Cargo.toml --bin lean-multisig-tests

test-core: core
	LEAN_MULTISIG_SO=build/lean_multisig_core.so cargo run --release --manifest-path tests/Cargo.toml --bin lean-multisig-tests

release:
	bash scripts/build-release.sh

test-release:
	@if [ ! -f build/lean_multisig_release.so ]; then echo "Run make release PROGRAM_CONFIG_INIT_KEY=... first"; exit 1; fi
	LEAN_MULTISIG_SO=build/lean_multisig_release.so LEAN_MULTISIG_RELEASE_INIT=1 cargo run --release --manifest-path tests/Cargo.toml --bin lean-multisig-tests

verify-release-rejects-dev-key:
	@if [ ! -f build/lean_multisig_release.so ]; then echo "Run make release PROGRAM_CONFIG_INIT_KEY=... first"; exit 1; fi
	LEAN_MULTISIG_SO=build/lean_multisig_release.so LEAN_MULTISIG_VERIFY_REJECT_DEV_INIT=1 cargo run --release --manifest-path tests/Cargo.toml --bin lean-multisig-tests

check-effects-boundary:
	@if grep -rn "sysInvokeSignedC\|systemTransfer\|accLamportsOffset\|rawStore.*accDataLenOffset\|accDataLenOffset.*rawStore" LeanMultisig/Program/ LeanMultisig/Geppetto/; then \
		echo "ERROR: raw CPI, lamport mutation, or account resize found outside LeanMultisig/Effects/"; \
		exit 1; \
	fi
	@echo "[PASS] Effects boundary check: no raw CPI, lamport mutation, or resize in Program/ or Geppetto/"

test-ts: build/lean_multisig.so
	npm --prefix tests/ts test

diff-fuzz: build/lean_multisig.so
	$(LAKE) env lean --run scripts/DiffOracle.lean | cargo run --release --manifest-path tests/Cargo.toml --bin diff_fuzz -- build/lean_multisig.so

proofs:
	$(LAKE) env lean scripts/Axioms.lean

clean:
	rm -rf build

.PHONY: spec test test-geppetto test-core test-ts diff-fuzz proofs check-effects-boundary clean
