# codex-8e3d · #207. From research/burnside-star run bash rank/Four.sh.
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d "${TMPDIR:-/tmp}/math-lean-codex-8e3d-four.XXXXXXXX")
trap 'rm -f -- "$tmp/weights" "$tmp/forms"; rmdir -- "$tmp"' EXIT
stack=$(ulimit -s)
if [[ "$stack" != unlimited && "$stack" -lt 32768 ]]; then ulimit -s 32768; fi
case "$*" in
  '') target=FourRoots; node rank/Diagonal.mjs ;;
  --single) target=Single ;;  # codex-8e3d · #213
  --path) target=PathJet; node rank/Path.mjs ;;  # codex-8e3d · #218
  *) echo 'Usage: bash rank/Four.sh [--single|--path]' >&2; exit 2 ;;
esac
"${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra code/circuits/StarWeights.cpp -o "$tmp/weights"
"$tmp/weights" --dual > "$tmp/forms"
STAR_WEIGHTS="$tmp/forms" node "rank/$target.mjs"
