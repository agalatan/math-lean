#!/usr/bin/env bash
set -euo pipefail
repo=$(cd "${1:?pass the math-lean checkout}" && pwd)
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
"${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -Werror Cubic.cpp -o "$work/cubic"
"$work/cubic" "$work/shifts"
python3 -B Cases.py "$repo" > "$work/literals.json"
cat Shift.mjs Joint.inc > "$work/seven.mjs"
node "$work/seven.mjs" "$repo" "$work/shifts" "$work/literals.json"
python3 -B Profile.py "$repo" "$work/shifts" | diff -u Profile.check -
echo 'Profiles reproduced.'
cat Lower.mjs Third.inc > "$work/comparison.mjs"
node "$work/comparison.mjs" "$repo"
python3 -B Cycle.py
