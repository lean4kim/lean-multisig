#!/usr/bin/env bash
set -euo pipefail

LAKE="${LAKE:-$HOME/.elan/bin/lake}"
TEST_INIT_KEY="GmaDrppBC7P5ARKV8g3djiwP89vz1jLK23V2GBjuAEGB"
INIT_KEY="${PROGRAM_CONFIG_INIT_KEY:-}"

if [ -z "$INIT_KEY" ]; then
  echo "ERROR: PROGRAM_CONFIG_INIT_KEY must be set to a base58 Solana pubkey for release builds." >&2
  exit 1
fi

if [ "$INIT_KEY" = "$TEST_INIT_KEY" ]; then
  echo "ERROR: PROGRAM_CONFIG_INIT_KEY must not be the dev/test fixture key ($TEST_INIT_KEY)." >&2
  exit 1
fi

WORDS=$(python3 - "$INIT_KEY" << 'PY'
import sys

ALPHABET = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
s = sys.argv[1]
n = 0
for ch in s:
    idx = ALPHABET.find(ch)
    if idx < 0:
        raise SystemExit(f"Invalid base58 char: {ch}")
    n = n * 58 + idx
raw = n.to_bytes((n.bit_length() + 7) // 8, "big") if n > 0 else b""
pad = 0
for ch in s:
    if ch == "1":
        pad += 1
    else:
        break
raw = (b"\x00" * pad) + raw
if len(raw) != 32:
    raise SystemExit(f"Expected 32-byte pubkey, got {len(raw)} bytes")
words = [int.from_bytes(raw[i:i+8], "little") for i in range(0, 32, 8)]
print(" ".join(f"0x{w:016x}" for w in words))
PY
)

read -r W0 W1 W2 W3 <<< "$WORDS"

REL_MOD="LeanMultisig/Program/ReleaseEntrypoint.lean"
cleanup() {
  rm -f "$REL_MOD"
}
trap cleanup EXIT

cat > "$REL_MOD" << EOF
import LeanMultisig.Program.Entrypoint

namespace LeanMultisig.Program.Release
open LeanSVM

def entrypoint (input : Ptr) : SolanaM Unit :=
  LeanMultisig.Program.entrypointWithInit $W0 $W1 $W2 $W3 input

end LeanMultisig.Program.Release
EOF

"$LAKE" build LeanMultisig.Program.ReleaseEntrypoint
mkdir -p build
"$LAKE" exe lean-svm build LeanMultisig.Program.ReleaseEntrypoint LeanMultisig.Program.Release.entrypoint -o build/lean_multisig_release.so
shasum -a 256 build/lean_multisig_release.so
