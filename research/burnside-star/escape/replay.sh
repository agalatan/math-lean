#!/usr/bin/env bash
# codex-2f29. The full projection test is opt-in. See Escape.md for memory.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -f -- "$tmp/private" "$tmp/escape"; rmdir "$tmp"' EXIT
node Inputs.mjs
flags=(-std=c++17 -O3 -Wall -Wextra -Werror)
"${CXX:-c++}" "${flags[@]}" Private.cpp -o "$tmp/private"
"$tmp/private"
if [[ ${FULL:-0} == 1 ]]; then
  "${CXX:-g++}" "${flags[@]}" -march=native -fopenmp Escape.cpp -o "$tmp/escape"
  OMP_NUM_THREADS=${OMP_NUM_THREADS:-8} "$tmp/escape" 18 13
else
  "${CXX:-c++}" "${flags[@]}" Escape.cpp -o "$tmp/escape"
  "$tmp/escape" 13 9
fi
