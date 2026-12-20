#!/usr/bin/env bash
# codex-2f29
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
repo="$(cd "${1:?pass the math-lean checkout path}" && pwd)"
cd "$repo/research/burnside-5"
if [[ "${2:-}" != --env ]]; then
  lake build --wfail Burnside5.Core.Free Mathlib.Tactic.Group Mathlib.Data.Nat.Choose.Lucas \
    Mathlib.Data.Matrix.Basic Mathlib.Data.ZMod.Basic
  exec lake env bash "$here/verify.sh" "$repo" --env
fi
temp="$(mktemp -d)"
trap 'rm -f "$temp"/*.olean; rmdir "$temp"' EXIT
export LEAN_PATH="$temp:$LEAN_PATH"
for mod in Petresco Pairing Exact12 Eliminate Swap Ten MarkedRows Marked MarkedProof Audit; do
  echo "Checking $mod"
  src="$here"
  if [[ "$mod" == Petresco ]]; then src="$here/../HWW34"; fi
  lean -j2 -s 131072 -DwarningAsError=true --root="$src" -o "$temp/$mod.olean" "$src/$mod.lean"
done
