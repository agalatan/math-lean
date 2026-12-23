#!/usr/bin/env bash
set -euo pipefail
repo=$(cd "${1:?pass the math-lean checkout}" && pwd)
cd "$(dirname "$0")"
w=$(mktemp -d)
trap 'rm -rf -- "$w"' EXIT
build() { "${CXX:-c++}" -std=c++17 -Wall -Wextra -Werror -O3 "$@"; }
build Control.cpp -o "$w/ctrl"
( "$w/ctrl" 9 && "$w/ctrl" 11 ) | diff -u Control.check -
echo "Control at 9 and 11 passed"
python3 -B Law/J2Data.py "$repo" > "$w/hww"
build Law/Basis.cpp -o "$w/basis"
"$w/basis" < "$w/hww" | diff -u Law/Basis.check -
python3 -B Fold/elementary.py < Law/Basis.check | diff -u Fold/elementary.check -
python3 -B Prices/Test16.py Law | diff -u Prices/Test16.check -
sed '/^void scan/,$d' Law/Basis.cpp > "$w/combine.cpp"
cat Prices/Prices.inc >> "$w/combine.cpp"
build "$w/combine.cpp" -o "$w/costs"
"$w/costs" Law < "$w/hww" > "$w/sums"
python3 -B Prices/Prices.py < "$w/sums" | diff -u Prices/Prices.check -
echo "Six and simultaneous bounds passed"
build Cover/Extra.cpp -o "$w/extra"
"$w/extra" Law/Basis.check < "$w/hww" > "$w/rows"
for k in Two Four; do
  python3 -B Cover/$k.py < "$w/rows" | diff -u Cover/$k.check -
done
PYTHONPATH=Cover python3 -B -c 'from Two import signed
import sys
for u,v in map(str.split,sys.stdin.read().splitlines()[1:]):
    if u.isdigit() and (len(u)!=4 or u[:2]!=u[2:]) and signed(u)[0]==u:
        print(u)' < "$w/rows" | diff -u Cover/compact/Types.check -
python3 -B Cover/Counts.py < "$w/rows" | diff -u Cover/cost.check -
build Cover/ind.cpp -o "$w/ind"
"$w/ind" Law/Basis.check < "$w/hww" > "$w/placements"
build Cover/Extras125.cpp -o "$w/price"
"$w/price" "$w/placements" 3 < Cover/cost.check | diff -u Cover/extras125.check -
build Cover/P14.cpp -o "$w/price"
"$w/price" "$w/placements" 14 < Cover/cost.check | diff -u Cover/pr14.check -
echo "Orbit and 125-point prices passed"
python3 -B Star/Transfer.py "$repo" | diff -u Star/Transfer.check -
for k in Common Positive; do
   node Star/$k.mjs "$repo" | diff -u Star/$k.check -
   build Star/$k.cpp -o "$w/star"
   "$w/star" 8 | diff -u Star/$k.stage -
   echo "Star $k passed"
done
if [[ ${2:-} == full ]]; then
   build -I Fold Cover/compact/Profiles.cpp -o "$w/profiles"
   "$w/profiles" 12 < Cover/compact/Types.check | diff -u Cover/compact/Profiles.check -
   echo '116 types through radius 12 passed'
   build Fold/main.cpp -o "$w/fold"
   "$w/fold" 13 < Law/Basis.check | diff -u Fold/q13 -
   echo 'Fold through radius 13 passed'
fi
echo 'Comparison checks passed.'
