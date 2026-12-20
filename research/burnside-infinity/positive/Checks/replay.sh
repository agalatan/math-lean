#!/bin/bash
# codex-2f29
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 -B replay.py
cxx="${CXX:-c++}"
for p in Fiber Discount; do
  "$cxx" -std=c++17 -O3 -Wall -Wextra -Werror "$p.cpp" -o "$tmp/$p"
done
"$tmp"/Fiber bbbaabbbababbbaabbbababbaaabbababb ababbaaabbababbbaabbbababbbaa | tee "$tmp"/Fiber.expected
python3 -B fiber.py "$tmp"/Fiber.expected
"$tmp"/Discount < seeds.txt > "$tmp"/DiscountCheck.expected
diff -u DiscountCheck.expected "$tmp"/DiscountCheck.expected
python3 -B Local/check_positive.py
if [[ "${FULL:-0}" == 1 ]]; then
  "$cxx" -std=c++17 -O3 -Wall -Wextra -Werror Distances.cpp -o "$tmp"/Distances
  "$tmp"/Distances 27 > "$tmp"/radius.csv 2> "$tmp"/cut.txt
  # The shorter word chosen among several matches may depend on the sort implementation.
  cut -d, -f1-4 radius.csv > "$tmp"/expected.csv
  cut -d, -f1-4 "$tmp"/radius.csv > "$tmp"/found.csv
  diff -u "$tmp"/expected.csv "$tmp"/found.csv
  cut -d' ' -f1 cut.txt > "$tmp"/expected.txt
  cut -d' ' -f1 "$tmp"/cut.txt > "$tmp"/found.txt
  diff -u "$tmp"/expected.txt "$tmp"/found.txt
fi
if [[ "${LOCAL25:-0}" == 1 ]]; then
  for p in front common; do
    "$cxx" -std=c++17 -O3 -Wall -Wextra -Werror "Local/$p.cpp" -o "$tmp/$p"
  done
  "$tmp"/front 0 25 > "$tmp"/full.csv 2> "$tmp"/moving.txt
  diff -u Local/full.csv "$tmp"/full.csv
  "$tmp"/common 25 > "$tmp"/c25.csv 2> "$tmp"/fixed.txt
  diff -u Local/c25.csv "$tmp"/c25.csv
fi
