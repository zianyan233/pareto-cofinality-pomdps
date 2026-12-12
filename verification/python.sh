#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -B exact.py
echo "PASS: exact profile, maximality, scalar flag, and bounded-search fixtures."
