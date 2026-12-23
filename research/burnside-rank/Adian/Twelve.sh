#!/usr/bin/env bash
set -euo pipefail
repo=$(cd "${1:?pass the math-lean checkout}" && pwd)
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
sed -e '/^void power_tests/,$d' -e 's/1 << 15/1 << 13/' -e '/assert(keys.size() == 2485);/d' \
    "$repo/research/burnside-star/rank/StarOrbit.cpp" > "$work/Depth12.cpp"
cat Depth12.inc >> "$work/Depth12.cpp"
"${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -Werror "$work/Depth12.cpp" -o "$work/Depth12"
"$work/Depth12" > "$work/Depth12.out"
diff -u Depth12.check "$work/Depth12.out"
python3 -B Compare.py "$work/Depth12.out"
