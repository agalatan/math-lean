#!/usr/bin/env bash
# codex-2f29. Run in an environment with Mathlib on LEAN_PATH.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -f -- "$temp"/*.olean; rmdir "$temp"' EXIT
export LEAN_PATH="$temp:$LEAN_PATH"
for module in Paths Norm Planes Induction Criterion Cores Lines Complete Shift; do
  lean -j2 -DwarningAsError=true --root="$here" -o "$temp/$module.olean" "$here/$module.lean"
done
lean -j2 -DwarningAsError=true --root="$here" "$here/Axioms.lean"
if [[ ${HWW:-0} == 1 ]]; then
  lean -j2 -s 131072 -DwarningAsError=true --root="$here" -o "$temp/HWW.olean" "$here/HWW.lean"
  lean -j2 -DwarningAsError=true --root="$here" "$here/HwwAxioms.lean"
fi
