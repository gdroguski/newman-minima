#!/usr/bin/env bash
# Sequential replay in a new directory. No dependency package is modified.
set -euo pipefail
cd "$(dirname "$0")"
packages="$(cd "${1:-.lake/packages}" && pwd)"
export PATH="$(lean --print-prefix)/bin:$PATH"
export LEAN_NUM_THREADS=2
build="$(mktemp -d "${TMPDIR:-/tmp}/newman-minima.XXXXXXXX")"
mkdir -p "$build/Five"
echo "Local build $build"
date -u '+UTC start %F %T'
lean --version
[[ "$(lean --version)" == *"version 4.35.0,"* ]]
expected=56a005855ea17e0b0958f73ec801ae140b0a1679
test -e "$packages/mathlib/.lake/build/lib/lean/Mathlib.olean"
if [[ -e "$packages/mathlib/.git" ]]; then
  test "$(git -C "$packages/mathlib" rev-parse HEAD)" = "$expected"
  echo "Mathlib HEAD $expected"
else
  echo "No Mathlib Git metadata. Expected revision $expected."
fi
export LEAN_PATH="$build"
for d in "$packages"/*/.lake/build/lib/lean; do
  if [[ -d "$d" ]]; then export LEAN_PATH="$LEAN_PATH:$d"; fi
done
while IFS= read -r m; do
  f="${m//.//}"
  echo "Building $m"
  shasum -a 256 "$f.lean"
  case "$m" in
    Challenge) opts=(-j1 -M 6200) ;;
    Flat*) opts=(-j2 -M 6200 -DmaxHeartbeats=6000000) ;;
    SquareRoot|ExplicitSqrt|VerifiedColor|Normalized|Constant|Degree*|Linear*|Endpoint|ArcOptimum|SharpNewman|Solution)
      opts=(-j1 -M 6200 -DwarningAsError=true) ;;
    *) opts=(-j2 -M 6200 -DwarningAsError=true) ;;
  esac
  lean "${opts[@]}" -o "$build/$f.olean" "$f.lean"
  leanchecker --verbose "$m"
done < modules.txt
echo 'Kernel replay passed.'
bash check-export.sh
