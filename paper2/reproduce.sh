#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

mkdir -p tables

echo "[1/3] Running ford_maynard_polytope.py (exact Fraction Table 2 + deterministic/quadrature Table 3)..."
python3 ford_maynard_polytope.py

echo "[2/3] Running chen_variational_sieve.py (linear sieve f, F + Table 1 + 4D overshoot + Pascadi identities)..."
python3 chen_variational_sieve.py

echo "[3/3] Running independent verification verify_paper2.py..."
python3 verify_paper2.py

echo "[DONE] All Paper 2 computations reproduced and verified."
