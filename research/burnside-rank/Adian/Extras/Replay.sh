#!/usr/bin/env bash
# Run as bash Extras/Replay.sh /path/to/math-lean.
set -euo pipefail
repo=$(cd "${1:?pass the math-lean checkout}" && pwd)
cd "$(dirname "$0")"
base=${2:-..}
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export PYTHONOPTIMIZE=0
flags=(-O3 -Wall -Wextra -Werror -std=c++17)
bash Merge.sh "$repo" "$base" | diff -u Merge.check -
echo 'Merge.check reproduced.'
"${CXX:-c++}" "${flags[@]}" -isystem "$repo/research/burnside-star/code" CubicSix.cpp -o "$work/six"
"$work/six" | diff -u CubicSix.check -
echo 'CubicSix.check reproduced.'
"${CXX:-c++}" "${flags[@]}" "$base/Cubic.cpp" -o "$work/cubic"
"$work/cubic" "$work/shifts" > "$work/cubic.out"
head -n "$(wc -l < "$work/cubic.out")" "$base/Cubic.check" | diff -u "$work/cubic.out" -
python3 -B Polar.py "$repo" "$work/shifts" | diff -u Polar.check -
echo 'Polar.check reproduced.'
python3 -B Six.py "$repo" | diff -u Short.check -
"${CXX:-c++}" "${flags[@]}" -I "$repo/research/burnside-infinity/positive/Checks" Six.cpp -o "$work/distance"
"$work/distance" | diff -u Six.check -
echo 'Short.check and Six.check reproduced.'
python3 -B "$repo/research/burnside-5/code/shear/adian-joint-turns.py" | diff -u JointTurns.check -
echo 'JointTurns.check reproduced.'
