#!/usr/bin/env bash
set -euo pipefail
repo=$(cd "${1:?pass the math-lean checkout}" && pwd)
cd "$(dirname "$0")"
base=${2:-..}
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
sed -e '/^void power_tests/,$d' -e 's/1 << 15/1 << 13/' -e '/assert(keys.size() == 2485);/d' \
    "$repo/research/burnside-star/rank/StarOrbit.cpp" > "$work/Merge.cpp"
cat Merge.inc >> "$work/Merge.cpp"
sed '/^    auto print=/i\
    mergers(b,a,all);
' "$base/Transport.inc" >> "$work/Merge.cpp"
grep -q 'mergers(b,a,all);' "$work/Merge.cpp"
"${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -Werror -isystem "$repo/research/burnside-star/code" "$work/Merge.cpp" -o "$work/Merge"
"$work/Merge" > "$work/Merge.out"
sed '/^assert len(Delta)/,$d' "$base/Transport.py" > "$work/Check.py"
cat Merge.py >> "$work/Check.py"
python3 -B "$work/Check.py" "$work/Merge.out"
