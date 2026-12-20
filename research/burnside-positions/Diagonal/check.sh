#!/bin/bash
set -eu
cd "$(dirname "$0")"
repo="${1:?Pass the absolute path to the math-lean checkout}"
out="$(mktemp -d)"
echo "Temporary binaries in $out"
for name in action/Double model/Check geometry/Signed midpoint/MidpointWidth; do
  bin="$out/${name##*/}"
  c++ -std=c++17 -O3 -Wall -Wextra -Werror "$name.cpp" -o "$bin"
  if [ "$name" = model/Check ]; then "$bin" model/kernel.txt; else "$bin"; fi
done
python3 geometry/Pointed.py
node model/loops.mjs "$repo"
