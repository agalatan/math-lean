#!/usr/bin/env bash
# codex-2f29
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
repo="$(cd "${1:?pass the math-lean checkout path}" && pwd)"
cd "$repo/research/burnside-5"
if [[ "${2:-}" != --env ]]; then
  lake build --wfail Burnside5.Core.FortyTwo Burnside5.Core.PCClass Burnside5.Core.Depth \
    Burnside5.Core.Mirror Burnside5.Core.Mid Mathlib.Data.Nat.Choose.Lucas
  exec lake env bash "$here/verify.sh" "$repo" --env
fi
temp="$(mktemp -d)"
trap 'rm -f "$temp"/*.olean; rmdir "$temp"' EXIT
export LEAN_PATH="$temp:$LEAN_PATH"
for mod in Table46 Pairing Flip Near Bridge Petresco PairLift Audit; do
  echo "Checking $mod"
  lean -j2 -s 131072 -DwarningAsError=true --root="$here" -o "$temp/$mod.olean" "$here/$mod.lean"
done
python3 "$here/HWWCenter.py" "$repo"
for mod in Action HWW42 PairLift; do
  node "$here/$mod.mjs" "$repo"
done
