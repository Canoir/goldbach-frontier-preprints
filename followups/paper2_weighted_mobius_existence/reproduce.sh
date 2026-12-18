#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"
python3 -B verify_fm_weighted_mobius.py
