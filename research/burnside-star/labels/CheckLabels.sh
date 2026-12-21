#!/usr/bin/env bash
# codex-2f29. With the pinned Lean and the existing Burnside5.Core modules on LEAN_PATH.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -f -- "$tmp"/*.olean; rmdir "$tmp"' EXIT
export LEAN_PATH="$tmp:$LEAN_PATH"
lean --version
node --version
for module in RootLabels Profiles Ordinary Propagation Rotation TriangleMap; do
  echo "Checking $module.lean"
  lean -j2 -s 131072 -DwarningAsError=true --root="$here" -o "$tmp/$module.olean" "$here/$module.lean"
done
node "$here/Partial.mjs"
node "$here/Obstruction.mjs"
python3 -B "$here/../wheel/Orbit25.py"
python3 -B "$here/Third.py"
echo 'All local checks passed.'
