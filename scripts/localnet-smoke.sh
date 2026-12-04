#!/usr/bin/env bash
set -euo pipefail

if ! command -v solana-test-validator >/dev/null 2>&1; then
  echo "solana-test-validator not found in PATH. Install Solana CLI to run live localnet smoke tests."
  exit 1
fi

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
SO_PATH="${1:-$ROOT_DIR/build/lean_multisig.so}"

if [ ! -f "$SO_PATH" ]; then
  make -C "$ROOT_DIR"
fi

LEDGER_DIR="$(mktemp -d)"
cleanup() {
  if [ -n "${VALIDATOR_PID:-}" ]; then
    kill "$VALIDATOR_PID" >/dev/null 2>&1 || true
    wait "$VALIDATOR_PID" >/dev/null 2>&1 || true
  fi
  rm -rf "$LEDGER_DIR"
}
trap cleanup EXIT

solana-test-validator \
  --ledger "$LEDGER_DIR" \
  --bpf-program SQDS4ep65T869zMMBKyuUq6aD6EgTu8psMjkvj52pCf "$SO_PATH" \
  --reset \
  --quiet &
VALIDATOR_PID=$!

for _ in $(seq 1 30); do
  if curl -s -X POST http://127.0.0.1:8899 -H 'Content-Type: application/json' \
    -d '{"jsonrpc":"2.0","id":1,"method":"getHealth"}' | grep -q '"ok"'; then
    echo "solana-test-validator ready with lean_multisig.so at SQDS4ep65T869zMMBKyuUq6aD6EgTu8psMjkvj52pCf"
    exit 0
  fi
  sleep 1
done

echo "solana-test-validator failed to become healthy"
exit 1
