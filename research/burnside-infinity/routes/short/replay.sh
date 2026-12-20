#!/usr/bin/env bash
# SIGNED=1 regenerates 38, 40 and 42 only. FULL=1 regenerates all lists.
# See Minimum.md for memory and dependencies.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp "$src"/{*.cpp,*.py} "$tmp/"
cp -R "$src"/{long,two} "$tmp/"
cp "$src"/../../../burnside-pentagon/{hww.json,collect.mjs} "$tmp/"
cd "$tmp"
for n in 28 32; do
    awk -v n="$n" 'length($0)==n' two/representatives.txt >"long/rep$n.txt"
done
: >long/letters42.txt
cp long/unresolved.txt long/log36.txt
if [[ "${FULL:-0}" == 1 ]]; then
    export OMP_NUM_THREADS="${OMP_NUM_THREADS:-4}"
    g++ -O3 -std=c++17 two/Syllables.cpp -o Syllables
    g++ -O3 -std=c++17 -fopenmp Parallel.cpp -o Parallel
    g++ -O3 -std=c++17 -fopenmp Letters.cpp -o Letters
    ./Syllables 32 > small.txt
    cmp small.txt two/representatives.txt
    for n in 28 32 34 36; do
        code=0
        ./Parallel "$n" > "new$n.txt" 2> "long/log$n.txt" || code=$?
        if [[ "$n" == 36 ]]; then
            test "$code" -eq 1
            grep -q '^36 pruned classes=878 .*d-1=99' "long/log$n.txt"
        else
            test "$code" -eq 0
        fi
        cmp "new$n.txt" "long/rep$n.txt"
    done
elif [[ "${SIGNED:-0}" == 1 ]]; then
    "${CXX:-c++}" -O3 -std=c++17 Letters.cpp -o Letters
fi
if [[ "${FULL:-0}" == 1 || "${SIGNED:-0}" == 1 ]]; then
    for n in 38 40 42; do
        ./Letters "$n" > "new$n.txt"
        cmp "new$n.txt" "long/letters$n.txt"
    done
fi
python3 -B Minimum.py > results
diff -u "$src/Minimum.expected" results
python3 -B verify_tables.py
