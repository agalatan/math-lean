#!/usr/bin/env bash
# Compile the article of a project, strictly: <project>/main.tex -> <project>/main.pdf.
#
#   scripts/build_pdf.sh <project>            the author: build, and write the tracked main.pdf
#   scripts/build_pdf.sh --check <project>    CI and reviewers: build, and check the committed main.pdf
#   scripts/build_pdf.sh --hash <project>     print the hash of the article's sources
#
# The author of a change to an article runs the first form, repairs the source until the build is clean, and commits
# main.pdf together with the source (AGENTS.md). The build is clean when latexmk succeeds and the log of the last
# run has no warning of LaTeX, of a package, of a class or of pdfTeX (undefined references and citations are among
# them), no overfull box and no missing character. Underfull boxes are listed but do not fail the build.
#
# The PDF is stamped with the SHA-256 of the article's sources (the key /SourceHash of its information dictionary).
# The sources are the files of the project that the routing of CI counts as the article (scripts/projects.py):
# `.tex`, `.bib`, `.sty`, `.cls`, `.bst` anywhere outside research/, and everything under figures/. --check compiles
# the article in the same strict way on the machine at hand and then requires that the committed main.pdf carries
# the hash of the committed sources: a PDF that was not rebuilt after the last change of the source does not pass.
# The bytes of the PDF differ between TeX installations, so they are not compared.
#
# The build runs from scratch in <project>/.tex-build (git-ignored), with a fixed SOURCE_DATE_EPOCH, so the same
# source gives the same bytes on the same TeX installation. Needs latexmk and pdfLaTeX (TeX Live or MacTeX).
set -euo pipefail
mode=build
case "${1:-}" in --check) mode=check; shift ;; --hash) mode=hash; shift ;; esac
project=${1:?usage: scripts/build_pdf.sh [--check|--hash] <project>}; project=${project%/}
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
cd "$root/$project"
[ -f main.tex ] || { echo "$project has no main.tex" >&2; exit 2; }

hash=$(python3 - <<'PY'
import hashlib, pathlib
SUFFIXES = (".tex", ".bib", ".sty", ".cls", ".bst")
total = hashlib.sha256()
for path in sorted(p for p in pathlib.Path(".").rglob("*") if p.is_file()):
    parts = path.parts
    if parts[0] in (".tex-build", ".lake", "research") or not (path.suffix in SUFFIXES or parts[0] == "figures"):
        continue
    total.update(f"{path.as_posix()}\0{hashlib.sha256(path.read_bytes()).hexdigest()}\n".encode())
print(total.hexdigest())
PY
)
if [ "$mode" = hash ]; then echo "$hash"; exit 0; fi

export SOURCE_DATE_EPOCH=${SOURCE_DATE_EPOCH:-1767225600} FORCE_SOURCE_DATE=1
out=.tex-build   # a fixed, git-ignored directory: pdfTeX derives the PDF's /ID from the output path
rm -rf "$out"; mkdir -p "$out"
if ! latexmk -pdf -interaction=nonstopmode -halt-on-error -output-directory="$out" \
     -usepretex="\\pdfinfo{/SourceHash ($hash)}" main.tex > "$out/latexmk.log" 2>&1; then
  tail -40 "$out/latexmk.log"; echo "::error::${project}/main.tex does not compile"; exit 1
fi

# the log wraps lines at 79 characters: a warning starts a line, and the next two lines are shown for context
strict='Warning|^Overfull \\[hv]box|^Missing character'
if grep -qE "$strict" "$out/main.log"; then
  grep -E -A2 "$strict" "$out/main.log"
  echo "::error::${project}/main.tex: $(grep -cE "$strict" "$out/main.log") warning(s) or overfull box(es); the build must be clean"
  exit 1
fi
under=$(grep -c '^Underfull' "$out/main.log" || true)
[ "$under" = 0 ] || echo "note: $under underfull box(es) (not an error); see ${project}/${out}/main.log"
grep -aq "/SourceHash ($hash)" "$out/main.pdf" || { echo "::error::the built PDF does not carry its source hash"; exit 1; }

if [ "$mode" = build ]; then
  cp "$out/main.pdf" main.pdf
  echo "clean build: wrote ${project}/main.pdf ($(wc -c < main.pdf | tr -d ' ') bytes, sources ${hash:0:12}); commit it with the source"
else
  [ -f main.pdf ] || { echo "::error::${project}/main.pdf is missing: run scripts/build_pdf.sh ${project} and commit it"; exit 1; }
  if ! grep -aq "/SourceHash ($hash)" main.pdf; then
    echo "::error::${project}/main.pdf was not built from the current sources (expected source hash ${hash:0:12}): run scripts/build_pdf.sh ${project} and commit the result"
    exit 1
  fi
  echo "clean build, and ${project}/main.pdf was built from the current sources (${hash:0:12})"
fi
