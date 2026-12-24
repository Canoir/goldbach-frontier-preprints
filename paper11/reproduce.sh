#!/usr/bin/env bash
set -euo pipefail
LAKE_BIN="${LAKE_BIN:-$(command -v lake || echo "$HOME/.elan/bin/lake")}"
python3 explore_frontier12.py
python3 certify_frontier12_deep.py
python3 probe_frontier12_sub0034.py
(cd lean4 && "$LAKE_BIN" build && "$LAKE_BIN" env lean VerifyAxioms.lean)
