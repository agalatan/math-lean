#!/usr/bin/env bash
# Keep the 41,854-factor straight-line program in temporary storage.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$src"/limits "$src"/*.py "$src"/*.cpp "$src"/a-x34.txt "$src"/rows.txt "$tmp/"
cd "$tmp"
python3 -B direct.py
cmp core.txt "$src/core.txt"
cmp eight-roots.txt "$src/eight-roots.txt"
c++ -std=c++17 -O3 closure.cpp -o closure
./closure
(cd limits && python3 -B three.py && python3 -B optimal.py && python3 -B Independent.py && python3 -B TwoPrefix.py)
cmp limits/ThreeRoots.txt "$src/limits/ThreeRoots.txt"
python3 -B fast.py 0 8
python3 -B lift.py
python3 -B - <<'PY'
from hashlib import sha256
from pathlib import Path
assert sha256(Path('product.txt').read_bytes()).hexdigest() == '6f3df9912e6746c32b738ff86a7755c0792dd46e1ab775812cb82897d3c05c09'
PY
c++ -std=c++17 -O3 probe.cpp -o probe
./probe < product.txt
python3 -B whole.py
c++ -std=c++17 -O3 windows.cpp -o windows
./windows < core.txt
