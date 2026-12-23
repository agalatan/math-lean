#!/usr/bin/env bash
# Run with bash Replay.sh /absolute/path/to/math-lean [joint]
set -euo pipefail
repo=$(cd "${1:?pass the path to math-lean}" && pwd)
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
here="$PWD"
mkdir -p "$work/Audit"
(
  cd "$work"
  python3 -B "$here"/make125.py 0 250 5
  python3 -B "$here"/witness125.py
)
for mod in Table Data Relation; do
  cmp "$work/Audit/$mod.lean" "Audit/$mod.lean"
done
for name in ordinary lowwr; do
  python3 -B Review/$name.py | diff -u Review/$name.check -
done
"${CXX:-c++}" -std=c++17 -O3 Review/cross.cpp -o "$work/cross"
"$work/cross" | diff -u Review/cross.check -
for name in probe probe2; do
  "${CXX:-c++}" -std=c++17 -O3 -I "$repo/research/burnside-frontier/code" Review/$name.cpp -o "$work/$name"
  (cd "$repo"; "$work/$name") | diff -u "Review/${name/probe/grid}.check" -
done
if [[ ${2:-} == joint ]]; then
  "${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -Werror Joint.cpp -o "$work/joint"
  "$work/joint" 13 < "$repo/research/burnside-widths/data/J1.txt" | diff -u Joint.check -
fi
echo 'Certificates regenerated exactly. Comparison checks passed.'
