#!/usr/bin/env bash
# codex-2f29. The bounded searches are optional.
set -euo pipefail
cd "$(dirname "$0")"
repo=$(cd ../../../.. && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 -B Sharp.py
node Transverse.mjs "$repo" | tee "$tmp/cover"
diff -u Transverse.txt "$tmp/cover"
if [[ ${1:-} == --search ]]; then
  python3 -B Test76.py --search > "$tmp/words"
  sed '/^int main/,$d' ../Control/Fox.cpp > "$tmp/Fox.hpp"
  c++ -std=c++17 -O3 -Wall -Wextra -I"$tmp" Search.cpp -o "$tmp/search"
  for run in standard broader fox; do
    case "$run" in
      standard) args=(1024 175 6) ;;
      broader) args=(768 150 14) ;;
      fox) args=(1024 200 3) ;;
    esac
    "$tmp/search" "${args[@]}" < "$tmp/words" > "$tmp/$run.txt"
    diff -u "$run.txt" "$tmp/$run.txt"
  done
fi
