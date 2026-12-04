LAKE ?= $(HOME)/.elan/bin/lake

build/lean_multisig.so: LeanMultisig.lean LeanMultisig/Program/Entrypoint.lean lakefile.toml lean-toolchain
	$(LAKE) build
	mkdir -p build
	$(LAKE) exe lean-svm build LeanMultisig.Program.Entrypoint LeanMultisig.Program.entrypoint -o build/lean_multisig.so
	shasum -a 256 build/lean_multisig.so

spec:
	$(LAKE) build LeanMultisig

proofs:
	$(LAKE) env lean scripts/Axioms.lean

clean:
	rm -rf build

.PHONY: spec proofs clean
