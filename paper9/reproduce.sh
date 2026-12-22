#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"
python3 -B verify_frontier10.py
python3 -B verify_frontier10_ultra.py
