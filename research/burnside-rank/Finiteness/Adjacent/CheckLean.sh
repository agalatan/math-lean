#!/usr/bin/env bash
# codex-2f29. Use a built burnside-5 or pass --env with its LEAN_PATH.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../../.." && pwd)
if [[ ${1:-} != --env ]]; then
  cd "$repo/research/burnside-5"
  lake build --wfail Burnside5.Core.FortyTwo Burnside5.Core.PCClass Burnside5.Core.Depth
  exec lake env bash "$here/CheckLean.sh" --env
fi
cd "$here"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp:$LEAN_PATH"
base="$repo/research/burnside-positions/HWW34"
run() {
  lean -j1 -s131072 -DwarningAsError=true --root="$1" -o "$tmp/$2.olean" "$1/$2.lean"
}
if [[ ${2:-} != --built-bridge ]]; then
  for mod in Table46 Pairing Flip Near Bridge; do run "$base" "$mod"; done
fi
for mod in Compression Position Adjacent; do run "$here" "$mod"; done
