#!/bin/bash
set -euo pipefail
# For locally trusted sources only. This is a convenience check for macOS,
# where the official Linux bubblewrap sandbox is unavailable.
# No GitHub dispatch, submission, credential or network access is required
# once the pinned packages and tools have been installed.
if [[ $# != 1 || "$1" != "--trusted-local" ]]; then
  echo "Usage: ./compare-local.sh --trusted-local" >&2
  echo "Only for a trusted checkout. This runs Comparator without its Linux sandbox." >&2
  exit 2
fi
cd "$(dirname "$0")"
out=$(mktemp -d "${TMPDIR:-/tmp}/newman-minima-compare.XXXXXXXX")
echo "Local proof exports will remain in $out"
export PATH="$(lean --print-prefix)/bin:$PATH"
for tool in lake python3 leanexport con-ron; do
  command -v "$tool" >/dev/null || { echo "Missing tool: $tool" >&2; exit 1; }
done
lake build Challenge Solution
decls=()
while IFS= read -r t; do decls+=("$t"); done < <(python3 -EB -c 'import json;print(*json.load(open("comparator.json"))["theorem_names"],sep="\n")')
test "${#decls[@]}" -eq 12
lean --version
# Add the primitive roots used by the Lean 4.35 Comparator export command.
targets=(Quot Quot.mk Quot.lift Quot.ind "${decls[@]}" propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd
         Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList
         Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam)
echo "Exporting Challenge and Solution"
lake env leanexport Challenge -- "${targets[@]}" > "$out/challenge.ndjson"
lake env leanexport Solution -- "${targets[@]}" | python3 -EB audit_export.py "${decls[@]}" > "$out/solution.ndjson"
(cd "$out" && wc -lc challenge.ndjson solution.ndjson)
echo "Running con-ron on the Solution target closure"
con-ron --verified --jobs=1 "$out/solution.ndjson"
echo "Comparing fresh local exports without the Linux sandbox"
lake comparator --config comparator.json --challenge-from-export "$out/challenge.ndjson" --solution-from-export "$out/solution.ndjson" --inadvisably-no-sandbox
