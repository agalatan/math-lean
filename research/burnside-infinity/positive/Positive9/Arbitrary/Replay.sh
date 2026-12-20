#!/bin/bash
set -eu
cd "$(dirname "$0")"
base="$PWD"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
python3 -B "$base/Plans.py"
node "$base/Sample.mjs"
c++ -O3 -std=c++17 "$base/Screen.cpp" -o screen
cat plans plans6 | ./screen >screen.log
cat screen.log
python3 -B "$base/Refine.py"
node "$base/Pairs.mjs"
c++ -O3 -std=c++17 "$base/Pairs.cpp" -o pairs
./pairs <cases
