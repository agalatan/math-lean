# research/burnside-star/rank/replay.sh
# codex-2127 · research only, task #195
# Run with bash rank/replay.sh from research/burnside-star.
set -euo pipefail
work=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/math-lean-codex-2127-rank.XXXXXXXX")
trap 'rm -f -- "$tmp/weights" "$tmp/forms" "$tmp/pairs" "$tmp/directions"; rmdir -- "$tmp"' EXIT
stack=$(ulimit -s)
if [[ "$stack" != unlimited && "$stack" -lt 32768 ]]; then ulimit -s 32768; fi
cd "$work/.."
case "$*" in
   --radius) bash code/circuits/replay.sh --radius16 ;;
   '') "${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra code/circuits/StarWeights.cpp -o "$tmp/weights"
       "$tmp/weights" --dual > "$tmp/forms"
       STAR_WEIGHTS="$tmp/forms" node "$work/Check27.mjs"
       node "$work/Lines.mjs"
       node "$work/Second.mjs"
       "${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra "$work/PairSupport.cpp" -o "$tmp/pairs"
       "$tmp/pairs"
       "${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra "$work/Directions.cpp" -o "$tmp/directions"
       "$tmp/directions" ;;
   *) echo 'Usage: bash rank/replay.sh [--radius]' >&2; exit 2 ;;
esac
