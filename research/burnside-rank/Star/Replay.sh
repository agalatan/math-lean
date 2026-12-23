#!/usr/bin/env bash
set -euo pipefail
repo=$(cd "${1:?pass the math-lean checkout}" && pwd)
cd "$(dirname "$0")"
w=$(mktemp -d)
trap 'rm -rf -- "$w"' EXIT
build() { "${CXX:-c++}" -std=c++17 -Wall -Wextra -Werror -O3 "$@"; }
python3 -B Law/J2Data.py "$repo" > "$w/hww"
build Cover/Extra.cpp -o "$w/extra"
"$w/extra" Law/Basis.check < "$w/hww" > "$w/rows"
for k in Two Four; do
  python3 -B Cover/$k.py < "$w/rows" | diff -u Cover/$k.check -
done
python3 -B Twists/Orbit.py < "$w/rows" | diff -u Twists/Orbit.check -
echo "Finite collector and transported orbit checks passed"
python3 -B Star/Words.py | diff -u Star/Words.check -
python3 -B Star/TwoLayers.py | diff -u Star/TwoLayers.check -
python3 -B Star/Transfer.py "$repo" | diff -u Star/Transfer.check -
for k in Common Positive PairStar; do
   node Star/$k.mjs "$repo" | diff -u Star/$k.check -
done
for k in Common Positive; do
   build Star/$k.cpp -o "$w/star"
   "$w/star" 8 | diff -u Star/$k.stage -
done
echo "Two layers, pentagon transfer, HWW tests and two radius-eight actions passed"
(
cd Twists
python3 -B Check.py ../Law/Basis.check Products.txt | diff -u Check.check -
python3 -B Twists.py ../Law/Basis.check | diff -u Twists.check -
python3 -B Export.py | diff -u ../Audit7/Twists.lean -
if [ "${2:-}" = full ]; then
  build -I ../Fold ../Cover/compact/Profiles.cpp -o "$w/profiles"
  "$w/profiles" 13 < ../Cover/compact/Types.check | diff -u Profiles13.check -
  echo "116 types at 13 passed"
fi
)
echo "Twists, twenty products and Lean export passed"
build TM/Shift.cpp -o "$w/tm"
if [ "${2:-}" = full ]; then
  "$w/tm" 17 | diff -u TM/Shift.check -
  echo "Shifted Thue–Morse radius 17 passed"
else
  head -n 22 TM/Shift.check > "$w/expected"
  "$w/tm" 11 > "$w/small"
  grep -q '^all required loops checked$' "$w/small"
  head -n 22 "$w/small" | diff -u "$w/expected" -
  echo "Shifted Thue–Morse radius 11 passed"
fi
