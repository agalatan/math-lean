#!/usr/bin/env bash
# Run in a checkout with the neighboring j2 and burnside-pentagon folders.
set -eu
base=$(cd "$(dirname "$0")" && pwd)
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
cd "$scratch"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
python3 "$base/Audit.py"
python3 "$base/width/First.py" "$base/Shlepkin-89.csv" Catalogue.csv > First.csv
diff -u "$base/width/First.csv" First.csv
case "${1:-quick}" in
  quick)
    python3 "$base/word/Interleave.py"
    python3 "$base/word/Row33.py"
    python3 "$base/word/PairClasses.py" < words.txt
    node "$base/hww/Rows.mjs"
    node "$base/hww/Certificate.mjs"
    node "$base/hww/Interleaving.mjs"
    cp "$base/../../burnside-pentagon/hww.json" .
    cp "$base/algebra/audit.tsv" .
    python3 "$base/algebra/benchmark.py"
    python3 "$base/width/Primitive.py"
    ;;
  width)
    python3 "$base/width/Evaluate.py"
    python3 "$base/width/Triangular.py"
    diff -u "$base/width/Results.csv" Results.csv
    node "$base/width/Vectors.mjs"
    c++ -O3 -std=c++17 "$base/width/Check.cpp" -o check
    ./check < Plans.txt
    c++ -O3 -std=c++17 "$base/width/Triples.cpp" -o triples
    ./triples
    c++ -O3 -std=c++17 "$base/width/Pairs.cpp" -o pairs
    ./pairs Results.csv
    c++ -O3 -std=c++17 "$base/width/Based.cpp" -o based
    ./based 10 "$base/Shlepkin-89.csv"
    ;;
  algebra)
    cp "$base/../../burnside-pentagon/hww.json" .
    c++ -O3 -std=c++20 "$base/algebra/Ideals.cpp" -o ideals
    for mode in audit verify; do
      ./ideals "$mode" < words.txt > "$mode.tsv"
      diff -u "$base/algebra/$mode.tsv" "$mode.tsv"
    done
    python3 "$base/algebra/benchmark.py"
    ;;
  *) echo "Use quick, width or algebra" >&2; exit 2 ;;
esac
echo "Passed ${1:-quick}"
