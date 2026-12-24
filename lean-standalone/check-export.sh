#!/usr/bin/env bash
# Run with LEAN_PATH set (e.g. via "lake env").
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$(lean --print-prefix)/bin:$PATH"
proofs=()
while IFS= read -r n; do proofs+=("$n"); done < theorems.txt
proofs+=(NewmanGeneral.Osc.arc_bounds NewmanGeneral.Seed.biased_seed
  NewmanGeneral.FiniteWave.allocation NewmanGeneral.FiniteWave.synthesis
  NewmanGeneral.wave_bias NewmanGeneral.colorLaw NewmanGeneral.linear_lower
  Newman.octic_positive_global)
date -u '+UTC start %F %T'
lean --version
shasum -a 256 check-export.sh theorems.txt audit_export.py lean-toolchain
leanexport Solution -- "${proofs[@]}" |
  python3 -EB audit_export.py "${proofs[@]}" |
  con-ron --verified --jobs=1 --progress=25000 /dev/stdin
date -u '+UTC end %F %T'
echo 'Final proof export passed.'
