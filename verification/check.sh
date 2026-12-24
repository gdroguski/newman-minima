#!/usr/bin/env bash
# Quick source, archived replay and arithmetic checks. Does not launch Lean.
set -euo pipefail
cd "$(dirname "$0")"
python3 -EB audit.py
for file in five/check five/positive five/extras nineteen checks stress profile_check; do
  echo "Checking $file.py"
  python3 -EB "$file.py"
done
echo 'Source, record and arithmetic checks passed.'
