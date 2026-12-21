#!/usr/bin/env bash
# codex-2f29. Run in a Lean environment with Mathlib and Burnside5.Core.PCStep.
set -euo pipefail
repo=$(cd "${1:?pass the math-lean checkout}" && pwd)
here=$(cd "$(dirname "$0")" && pwd)
src="$repo/research/burnside-star/induction/lean"
temp=$(mktemp -d)
trap 'rm -f -- "$temp"/*.olean; rmdir "$temp"' EXIT
export LEAN_PATH="$temp:$LEAN_PATH"
lean --version
node --version
compile() {
  echo "Checking $2.lean"
  lean -j2 -s 131072 -DwarningAsError=true --root="$1" -o "$temp/$2.olean" "$1/$2.lean"
}
for module in Paths Norm Planes Induction Criterion Cores HWW; do
  compile "$src" "$module"
done
for module in Phase Four Character Reflection Radius Double Stabilize; do
  compile "$here" "$module"
done
node "$here/StarGap.mjs" "$repo"
node "$here/Rank.mjs"
node "$here/Fold.mjs" 9
echo 'All checks passed.'
