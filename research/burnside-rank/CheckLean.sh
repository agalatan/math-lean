#!/usr/bin/env bash
# codex-2f29. Use a matching template checkout with Mathlib available.
set -euo pipefail
repo=$(cd "${1:?pass the math-lean checkout}" && pwd)
cd "$(dirname "$0")"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
libs=$(printf '%s:' "$repo"/template/.lake/packages/*/.lake/build/lib/lean)
export LEAN_PATH="${libs%:}"
lean -j1 -DwarningAsError=true Binary.lean
lean -j1 -DwarningAsError=true Supports.lean
lean -j1 -DwarningAsError=true Symmetry.lean
lean -j1 -DwarningAsError=true AffineLift.lean
lean -j1 -DwarningAsError=true Extension.lean
lean -j1 -DwarningAsError=true KernelLift.lean
lean -j1 -DwarningAsError=true Beacon.lean
lean -j1 -DwarningAsError=true Transition.lean
lean -j1 -DwarningAsError=true Pentagon.lean
lean -j1 -DwarningAsError=true Sharpness.lean
lean -j1 -DwarningAsError=true Matching.lean
lean -j1 -DwarningAsError=true Mixed/MixedLifts.lean
lean -j1 -DwarningAsError=true Deck/FiveRows.lean
lean -j1 -DwarningAsError=true Deck/Axis.lean
