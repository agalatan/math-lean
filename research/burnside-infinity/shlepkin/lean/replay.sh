#!/usr/bin/env bash
# Run under lake env in research/burnside-5 with Core.SecondFortyTwo built.
set -eu
src=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cp "$src"/*.lean "$src/../../j2/lean/FiveCommutators.lean" "$out/"
cp "$src/../../positive/Lean/Positive.lean" "$src/../../positive/Lean/Positive34.lean" \
  "$src/../../positive/Formal/Single.lean" "$out/"
export LEAN_PATH="$out:$PWD/.lake/build/lib/lean:$LEAN_PATH"
for module in Shlepkin FiveCommutators Ratio JLine PairLaw Moves Proof33 Proof25 Proof1846 Proof297 Back1846 BackMore Catalogue Conditional Positive Positive34 Single Combined; do
  lean -j1 -s 131072 -DwarningAsError=true --root="$out" -o "$out/$module.olean" "$out/$module.lean"
  echo "checked $module"
done
