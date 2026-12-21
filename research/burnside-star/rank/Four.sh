# codex-8e3d · #207. From research/burnside-star run bash rank/Four.sh.
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d "${TMPDIR:-/tmp}/math-lean-codex-8e3d-four.XXXXXXXX")
trap 'rm -f -- "$tmp/weights" "$tmp/forms"; rmdir -- "$tmp"' EXIT
stack=$(ulimit -s)
if [[ "$stack" != unlimited && "$stack" -lt 32768 ]]; then ulimit -s 32768; fi
node rank/Diagonal.mjs
"${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra code/circuits/StarWeights.cpp -o "$tmp/weights"
"$tmp/weights" --dual > "$tmp/forms"
STAR_WEIGHTS="$tmp/forms" node rank/FourRoots.mjs
