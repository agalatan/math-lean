#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
(cd ../Checks && python3 -B replay.py)
python3 -B Four.py > "$tmp/four"
diff -u Four.expected "$tmp/four"
for src in Boundary45 Through55; do
  c++ -O3 -std=c++17 "$src.cpp" -o "$tmp/probe"
  "$tmp/probe" > "$tmp/check"
  diff -u "$src.rows" "$tmp/check"
done
PYTHONPATH="$PWD/../Checks" python3 -B Context.py > "$tmp/context"
cat "$tmp/context"
diff -u Context.expected "$tmp/context"
c++ -O3 -std=c++17 Suffix.cpp -o "$tmp/suffix"
"$tmp/suffix" > "$tmp/suffix.expected"
diff -u Suffix.expected "$tmp/suffix.expected"
if [ "${SKIP60:-0}" != 1 ]; then
  python3 -B Beyond.py > "$tmp/Run60.cpp"
  c++ -O3 -std=c++17 -I. "$tmp/Run60.cpp" -o "$tmp/run60"
  "$tmp/run60" > "$tmp/check60"
  diff -u Beyond.rows "$tmp/check60"
fi
PYTHONPATH="$PWD/../Checks" python3 -B Check60.py > "$tmp/check60log"
diff -u Check60.expected "$tmp/check60log"
cat "$tmp/check60log"
c++ -O3 -std=c++17 Pairs.cpp -o "$tmp/pairs"
"$tmp/pairs" > "$tmp/Pairs.rows" 2> "$tmp/Pairs.expected"
diff -u Pairs.rows "$tmp/Pairs.rows"
diff -u Pairs.expected "$tmp/Pairs.expected"
python3 -B Weights.py
c++ -O3 -std=c++17 RevCheck.cpp -o "$tmp/rev"
"$tmp/rev" > "$tmp/rev.expected"
diff -u RevCheck.expected "$tmp/rev.expected"
