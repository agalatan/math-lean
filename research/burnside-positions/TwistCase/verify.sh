#!/usr/bin/env bash
# codex-2f29. Usage: bash verify.sh /path/to/math-lean
set -eu
bundle="$(cd "$(dirname "$0")" && pwd)"
repo="$(cd "${1:?pass the math-lean checkout}" && pwd)"
cd "$repo/research/burnside-5"
if [[ "${2:-}" != --env ]]; then
  lake build --wfail Burnside5.Core.FibonacciOrbit Burnside5.Core.Free Burnside5.Core.Triangle Burnside5.Core.Single \
    Burnside5.Core.Residual Burnside5.Core.TriplePure Burnside5.Core.JIWord Burnside5.Core.EdgeCollapse \
    Burnside5.Core.TripleCentral Mathlib.GroupTheory.Nilpotent Mathlib.Data.Fintype.Perm \
    Mathlib.Data.ZMod.Basic Mathlib.GroupTheory.PGroup Mathlib.GroupTheory.Perm.Basic
  exec lake env bash "$bundle/verify.sh" "$repo" --env
fi
temp="$(mktemp -d)"
trap 'rm -f "$temp"/*.olean; rmdir "$temp"' EXIT
export LEAN_PATH="$temp:$LEAN_PATH"
for mod in TwistRow TwoShears InfinitePermAndTwistRow TwistTest Copies Columns Minus Sixth Audit; do
  case "$mod" in
    TwistRow|TwoShears) dir="$repo/research/burnside-positions" ;;
    InfinitePermAndTwistRow) dir="$repo/research/burnside-schreier/lean" ;;
    *) dir="$bundle" ;;
  esac
  echo "Checking $mod"
  lean -j2 -s 131072 -DwarningAsError=true --root="$dir" -o "$temp/$mod.olean" "$dir/$mod.lean"
done
for mod in FiniteModel NormSplit TripleQuotient; do
  python3 -B "$bundle/$mod.py"
done
