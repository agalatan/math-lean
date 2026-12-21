# research/burnside-star/code/circuits/replay.sh
# codex-2127 · research only, task #189
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/math-lean-codex-2127-circuits.XXXXXXXX")
trap 'rm -f -- "$tmp/weights" "$tmp/forms" "$tmp/radius"; rmdir -- "$tmp"' EXIT
stack=$(ulimit -s)
if [[ "$stack" != unlimited && "$stack" -lt 32768 ]]; then ulimit -s 32768; fi
case "${1:-}" in
  --radius|--radius16)
    "${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra FreeRadius.cpp -o "$tmp/radius"
    if [[ "$1" == --radius16 ]]; then "$tmp/radius" 16; else "$tmp/radius" 15; fi
    exit 0 ;;
  '') ;;
  *) echo 'Usage: bash code/circuits/replay.sh [--radius|--radius16]' >&2; exit 2 ;;
esac
"${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra StarWeights.cpp -o "$tmp/weights"
export STAR_WEIGHTS="$tmp/forms"
"$tmp/weights" --dual > "$STAR_WEIGHTS"
head -n 7 "$STAR_WEIGHTS"
node StarSupport.mjs
node StarIntersections.mjs
node VarianceCheck.mjs
node Cost.mjs
