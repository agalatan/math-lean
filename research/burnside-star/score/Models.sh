#!/usr/bin/env bash
# codex-2f29, task #209. Check the two independent lists of length-seven types.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -f -- "$tmp/Cyclic" "$tmp/magnus" "$tmp/hww"; rmdir "$tmp"' EXIT
node Layer.mjs | tee "$tmp/hww"
"${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -isystem ../code Cyclic.cpp -o "$tmp/Cyclic"
"$tmp/Cyclic" | tee "$tmp/magnus"
expected=$(sed -n 's/^80 40 //p' "$tmp/hww")
test -n "$expected"
test "$expected" = "$(sed -n 's/^ //p' "$tmp/magnus")"
echo 'Same forty length-seven types.'
