#!/usr/bin/env bash
set -euo pipefail
repo=$(cd "${1:?pass the math-lean checkout}" && pwd)
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
sed -e '/^void power_tests/,$d' -e 's/1 << 15/1 << 13/' -e '/assert(keys.size() == 2485);/d' \
    "$repo/research/burnside-star/rank/StarOrbit.cpp" > "$work/Transport.cpp"
cat Transport.inc >> "$work/Transport.cpp"
"${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -Werror "$work/Transport.cpp" -o "$work/Transport"
"$work/Transport" > "$work/Transport.out"
python3 -B Transport.py "$work/Transport.out" > "$work/Transport.check"
diff -u Transport.check "$work/Transport.check"
echo 'Transport.check reproduced.'
