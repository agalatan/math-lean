#!/bin/bash
set -eu
cd "$(dirname "$0")"
repo="${1:-../../../..}"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
node Central9.mjs "$repo/research/burnside-joint/code/Central.mjs" > "$tmp/data"
grep '^vec' "$tmp/data" | cut -d' ' -f2- >"$tmp/cols"
grep '^{' "$tmp/data" > "$tmp/residues.json"
grep -v -e '^vec' -e '^{' "$tmp/data"
base="$PWD"
c++ -O3 -std=c++17 Search.cpp -o "$tmp/search"
cd "$tmp"
python3 -B "$base/Support.py"
python3 -B "$base/Split.py"
./search 18 18 <split
./search 19 7 <split
./search 20 6 <split
./search 21 4 <split
python3 -B "$base/Witness.py"
for s in Classes Supports Forbidden;do
 diff -u "$base/$s.csv" "$s.csv"
done
