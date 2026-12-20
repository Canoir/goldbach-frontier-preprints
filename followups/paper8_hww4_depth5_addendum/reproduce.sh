#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -B verify_frontier9_v2.py
