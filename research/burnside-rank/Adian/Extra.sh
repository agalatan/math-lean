#!/usr/bin/env bash
set -euo pipefail
repo=$(cd "${1:?pass the math-lean checkout}" && pwd)
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
for name in Validate34 ChargeLength MergeCost; do
  "${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -Werror \
    -I "$repo/research/burnside-infinity/positive/Checks" \
    -I "$repo/research/burnside-star/score" "$name.cpp" -o "$work/$name"
  "$work/$name" | diff -u "$name.check" -
  echo "$name matched"
done
node Word.mjs "$repo" | diff -u Word.check -
echo 'Word matched'

sed -e '/^void power_tests/,$d' -e 's/1 << 15/1 << 11/' -e '/assert(keys.size() == 2485);/d' \
    "$repo/research/burnside-star/rank/StarOrbit.cpp" > "$work/Direction.cpp"
cat Direction.inc >> "$work/Direction.cpp"
"${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -Werror "$work/Direction.cpp" -o "$work/Direction"
"$work/Direction" | diff -u Direction.check -
echo 'Directions matched'
