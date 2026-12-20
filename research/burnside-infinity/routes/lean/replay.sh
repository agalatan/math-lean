#!/usr/bin/env bash
# Run with Burnside5.Core.FortyTwo and Mathlib on LEAN_PATH.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
for module in RadiusThree FirstFailure Powers Rows Moves Extra42 Mixed Window Weighted Reduction; do
  echo "Checking $module"
  "${LEAN:-lean}" -j1 -s 131072 -DwarningAsError=true --root="$src" -o "$out/$module.olean" "$src/$module.lean"
done
