#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"
mkdir -p tables

TMPDIR="$(mktemp -d)"
trap 'rm -rf "$TMPDIR"' EXIT

echo "[Paper 1] Compiling C++17 programs into temporary build directory..."
g++ -O3 -march=native -fopenmp -Wall -Wextra -std=c++17 \
    fq_goldbach_and_cosets.cpp -o "$TMPDIR/fq_goldbach_and_cosets" -lm
g++ -O3 -march=native -fopenmp -Wall -Wextra -std=c++17 \
    char3_congruence_and_monomials.cpp -o "$TMPDIR/char3_congruence_and_monomials" -lm

echo "[Paper 1] Running F_3[T] (deg <= 16) & F_5[T] (deg <= 9) Goldbach + 3-class cosets..."
"$TMPDIR/fq_goldbach_and_cosets" "$SCRIPT_DIR/tables/fq_goldbach_and_cosets.json"

echo "[Paper 1] Running F_3[T] mod-9/v_3, F_9[T] (deg <= 8), and symbolic monomial attribution..."
"$TMPDIR/char3_congruence_and_monomials" "$SCRIPT_DIR/tables/char3_congruence_and_monomials.json"

echo "[Paper 1] Running independent Python verification and algebraic checks..."
python3 verify_paper1.py

echo "[Paper 1] Reproduction complete. Compiled temporary binaries cleaned up automatically."
