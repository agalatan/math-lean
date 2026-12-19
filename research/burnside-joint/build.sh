# research/burnside-joint/build.sh
set -eu
out=${1:-Burnside-Joint.pdf}
base=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
set --
for paper in Burnside-Joint TripleSeven Radical Joint Crossing Limit; do
 for pass in 1 2; do
  pdflatex -interaction=nonstopmode -halt-on-error -output-directory="$work" "$base/manuscript/$paper.tex" > "$work/$paper.txt" || { cat "$work/$paper.txt"; exit 1; }
 done
 set -- "$@" "$work/$paper.pdf"
done
pdfunite "$@" "$out"
