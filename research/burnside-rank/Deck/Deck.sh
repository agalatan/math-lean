#!/usr/bin/env bash
set -euo pipefail
repo=$(cd "${1:?pass the math-lean checkout}" && pwd)
cd "$(dirname "$0")"
dir="$repo/research/burnside-rank"
scratch=$(mktemp -d)
trap 'rm -f "$scratch"/{base.cpp,probe.cpp,probe}; rmdir "$scratch"' EXIT
sed '/^int main(/,$d' "$dir/AffineTurns.cpp" > "$scratch/base.cpp"
cat Deck.inc >> "$scratch/base.cpp"
mode=${2:-quick}
case "$mode" in quick|--points|--exhaust) ;; *) echo "Use quick, --points or --exhaust" >&2; exit 2 ;; esac
python3 -B Anchor.py
for n in 21 22 20; do
    args=()
    cp "$scratch/base.cpp" "$scratch/probe.cpp"
    if [[ "$n" = 21 ]]; then
        sed '/^    vector<Str> t/,$d' "$dir/Mixed/Orbit.cpp" >> "$scratch/probe.cpp"
        archive="$dir/Mixed/Turns23.check"
        args=("$mode")
    elif [[ "$n" = 20 ]]; then
        sed '/    check(0,37584);/q' "$dir/Mixed/Orbit.cpp" >> "$scratch/probe.cpp"
        archive="$dir/Mixed/Turns23.check"
    else
        archive="$dir/Turns22.check"
    fi
    cat "At$n.inc" >> "$scratch/probe.cpp"
    c++ -pthread -O3 -std=c++17 -Wall -Wextra -Werror -Wno-unused-function -I"$repo/research/burnside-infinity/positive/Checks" "$scratch/probe.cpp" -o "$scratch/probe"
    "$scratch/probe" "$archive" ${args[@]+"${args[@]}"}
done
