#!/usr/bin/env bash
# Run from any directory. All TeX intermediates stay under the chosen build directory.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(realpath -m "${1:-$(mktemp -d)}")
cd "$here"
mkdir -p "$out"
export TZ=UTC SOURCE_DATE_EPOCH=1797120000 FORCE_SOURCE_DATE=1
python3 edits.py --check
xelatex --version >"$out/xelatex.version"
: >"$out/fonts.txt"
for font in "Noto Serif CJK SC" "Noto Sans CJK SC"; do
  fc-match "$font" >>"$out/fonts.txt"
done
for pass in 1 2; do
  xelatex -no-shell-escape -halt-on-error -file-line-error -interaction=nonstopmode \
    -output-directory="$out" GP-199.tex >"$out/pass-$pass.txt" 2>&1 ||
      { tail -40 "$out/pass-$pass.txt"; exit 1; }
done
pdfinfo "$out/GP-199.pdf" >"$out/pdfinfo.txt"
pdffonts "$out/GP-199.pdf" >"$out/pdffonts.txt"
if grep -E 'Overfull|Missing character|undefined references|^!|LaTeX Warning' "$out/GP-199.log"; then
  exit 1
fi
grep -Eq '^Pages:[[:space:]]+45$' "$out/pdfinfo.txt"
sha256sum "$out/GP-199.pdf"
