#!/usr/bin/env bash
# Build in isolation and replace the PDF only after successful typesetting.
set -euo pipefail
cd "$(dirname "$0")"
out="$(mktemp -d "${TMPDIR:-/tmp}/newman-paper.XXXXXXXX")"
export SOURCE_DATE_EPOCH=1798070400
flags=(--keep-logs)
if [[ "${1:-}" == "--offline" ]]; then flags+=(-C); fi
tectonic --version
tectonic -X compile "${flags[@]}" --outdir "$out" newman_minima.tex
if grep -E 'Overfull|Underfull|Missing character|Warning:|^!' "$out/newman_minima.log"; then
  echo 'Review the typesetting log before using this PDF.' >&2
  exit 1
fi
cp "$out/newman_minima.pdf" newman_minima.pdf
echo 'TeX build passed without layout, glyph, citation or reference warnings.'
