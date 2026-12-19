#!/usr/bin/env bash
# Compile the article of a project: <project>/main.tex -> <project>/main.pdf.
#
#   scripts/build_pdf.sh <project>
#
# Reproducible: with a fixed SOURCE_DATE_EPOCH and a fixed output directory, the same source gives the same bytes
# on the same TeX installation at the same path (so CI commits a PDF only when it really changed).
# CI runs this for every push that changes an article (as a check) and, on master, commits the PDF. Run locally, it
# leaves the result in <project>/.tex-build/main.pdf and does not touch the tracked main.pdf, which only CI commits.
set -euo pipefail
project=${1:?usage: scripts/build_pdf.sh <project>}; project=${project%/}
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
cd "$root/$project"
[ -f main.tex ] || { echo "$project has no main.tex" >&2; exit 2; }
export SOURCE_DATE_EPOCH=${SOURCE_DATE_EPOCH:-1767225600} FORCE_SOURCE_DATE=1
out=.tex-build   # a fixed, git-ignored directory: pdfTeX derives the PDF's /ID from the output path
mkdir -p "$out"
if ! latexmk -pdf -interaction=nonstopmode -halt-on-error -output-directory="$out" main.tex > "$out/latexmk.log" 2>&1; then
  tail -40 "$out/latexmk.log"; echo "::error::${project}/main.tex does not compile"; exit 1
fi
if grep -qE "LaTeX Warning: (Reference|Citation) .* undefined" "$out/main.log"; then
  grep -E "LaTeX Warning: (Reference|Citation) .* undefined" "$out/main.log" | sort -u
  echo "::error::${project}/main.tex has undefined references or citations"; exit 1
fi
if [ "${CI:-}" = true ]; then
  cp "$out/main.pdf" main.pdf   # CI: the artifact of a branch check; on master, the file that CI commits
  echo "built ${project}/main.pdf ($(wc -c < main.pdf | tr -d ' ') bytes)"
else
  # locally the tracked main.pdf is left alone, so that it cannot be committed by accident
  echo "built ${project}/${out}/main.pdf ($(wc -c < "$out/main.pdf" | tr -d ' ') bytes); the tracked main.pdf is CI's"
fi
