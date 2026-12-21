#!/usr/bin/env bash
# codex-2f29. With Mathlib and the Burnside5.Core modules on LEAN_PATH.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../.." && pwd)
tmp=$(mktemp -d)
trap 'rm -f -- "$tmp"/*.olean; rmdir "$tmp"' EXIT
export LEAN_PATH="$tmp:$LEAN_PATH"
lean --version
node --version
compile() {
  echo "Checking $2.lean"
  lean -j2 -s 131072 -DwarningAsError=true --root="$1" -o "$tmp/$2.olean" "$1/$2.lean"
}
compile "$repo/research/burnside-positions" TwistRow
compile "$repo/research/burnside-positions/HWW34" Pairing
for module in Substitution Factors Shorter CoreTest Twists Marks Wheel Recovery; do
  compile "$here" "$module"
done
node "$here/Words.mjs"
echo 'All substitution checks passed.'
