#!/usr/bin/env bash
# codex-2f29, run with a pinned checkout and a C++17 compiler.
set -euo pipefail
repo=$(cd "${1:?pass the math-lean checkout}" && pwd)
cd "$(dirname "$0")"
dir="$repo/research/burnside-rank"
scratch=$(mktemp -d)
trap 'rm -f "$scratch/Orbit.cpp" "$scratch/run"; rmdir "$scratch"' EXIT
sed '/^int main(/,$d' "$dir/AffineTurns.cpp" > "$scratch/Orbit.cpp"
cat Orbit.cpp >> "$scratch/Orbit.cpp"
c++ -pthread -O3 -std=c++17 -Wall -Wextra -Werror -Wno-unused-function -I"$repo/research/burnside-infinity/positive/Checks" "$scratch/Orbit.cpp" -o "$scratch/run"
"$scratch/run" Turns23.check "${@:2}"
