#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3 -B scripts/inventory.py "$@"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
lake build
lake env lean AxiomGate.lean
