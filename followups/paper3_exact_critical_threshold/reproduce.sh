#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"
python3 -B verify_gm_critical_threshold.py
