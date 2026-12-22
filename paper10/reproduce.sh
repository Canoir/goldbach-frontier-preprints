#!/usr/bin/env bash
set -euo pipefail
python3 certify_frontier11.py
python3 certify_frontier11_mega.py
python3 probe_frontier11_deep_mega.py
(cd lean4 && lake build && lake env lean VerifyAxioms.lean)
