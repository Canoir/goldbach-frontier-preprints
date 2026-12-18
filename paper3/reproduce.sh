#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

mkdir -p tables

echo "[1/3] Running gallagher_duality_exponents.py (Tables 1 and 2 exact rational verification)..."
python3 gallagher_duality_exponents.py

echo "[2/3] Running gm_bilinear_obstruction.py (Theorem 1.4 four-branch dominance, 8/93 & 16/135, exact LP Table 3)..."
python3 gm_bilinear_obstruction.py

echo "[3/3] Running independent verification verify_paper3.py..."
python3 verify_paper3.py

echo "[DONE] All Paper 3 computations reproduced and verified."
