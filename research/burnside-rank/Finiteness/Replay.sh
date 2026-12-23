#!/usr/bin/env bash
# Run from any directory after scripts/packages.sh template.
set -euo pipefail
cd "$(dirname "$0")"
repo=$(cd ../../.. && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
libs=$(printf "%s:" "$repo"/template/.lake/packages/*/.lake/build/lib/lean)
export LEAN_PATH="$tmp:${libs%:}"
(
  cd Lift
  lean -j1 -DwarningAsError=true -o "$tmp/Criterion.olean" Criterion.lean
  lean -j1 -DwarningAsError=true -o "$tmp/Lift.olean" Lift.lean
)
lean -j1 -DwarningAsError=true Index/JoinGrowth.lean
lean -j1 -DwarningAsError=true Fox/FoxCost.lean
python3 -B Index/IndexBounds.py
python3 -B Index/TestMarks.py
python3 -B Lift/CheckPC.py "$repo"
python3 -B Lift/Natural.py > "$tmp/words"
diff -u Lift/Natural.txt "$tmp/words"
for check in CheckChain CheckNatural; do
  c++ -std=c++17 -O3 -Wall -Wextra -I"$repo/research/burnside-infinity/positive/Checks" "Lift/$check.cpp" -o "$tmp/$check"
done
"$tmp/CheckChain"
"$tmp/CheckNatural" < "$tmp/words"
c++ -std=c++17 -O3 -Wall -Wextra Fox/Check.cpp -o "$tmp/check"
for table in costs primitive; do
  "$tmp/check" < "Fox/$table.txt" | tee "$tmp/$table"
  diff -u "Fox/$table.out.txt" "$tmp/$table"
done
(
  cd Control
  python3 -B Audit.py "$repo"
  python3 -B Orbit.py
  python3 -B Guard.py
)
if [[ ${1:-} == --full ]]; then
  python3 -B Baseline/LightMoves.py "$repo"
  c++ -std=c++17 -O3 -Wall -Wextra Control/Fox.cpp -o "$tmp/search"
  "$tmp/search" 64 near < "$tmp/words"
fi
