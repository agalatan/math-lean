#!/usr/bin/env bash
# codex-2f29. Supply the math-lean checkout with template packages built.
set -euo pipefail
repo=$(cd "${1:?pass path to math-lean}" && pwd)
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -f "$tmp/FiveRows.olean" "$tmp/FiveRows.olean.private" "$tmp/FiveRows.olean.server" "$tmp/FiveRows.ir"; rmdir "$tmp"' EXIT
libs=$(printf "%s:" "$repo"/template/.lake/packages/*/.lake/build/lib/lean)
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
export LEAN_PATH="$tmp:${libs%:}"
(cd ../Deck && lean -j1 -DwarningAsError=true -o "$tmp/FiveRows.olean" FiveRows.lean)
lean -j1 -DwarningAsError=true Shear.lean
lean -j1 -DwarningAsError=true Collapse.lean
