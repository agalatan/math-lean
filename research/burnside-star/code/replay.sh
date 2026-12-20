# research/burnside-star/code/replay.sh
# codex-2127. Run with bash. Keep build products outside the checkout.
set -euo pipefail
cd "$(dirname "$0")/.."
case "${1:-}" in
  ''|--quick) ;;
  *) echo 'Usage: bash code/replay.sh [--quick]' >&2; exit 2 ;;
esac
for name in Origin StarCharacter Local Cubic Geometry; do
  echo "Checking $name"
  node "code/$name.mjs"
done
if [[ "${1:-}" == --quick ]]; then exit 0; fi
out=$(mktemp -d "${TMPDIR:-/tmp}/math-lean-codex-2127-star.XXXXXXXX")
trap 'rm -f -- "$out/StarSlopes" "$out/StarMoments"; rmdir -- "$out"' EXIT
stack=$(ulimit -s)
if [[ "$stack" != unlimited && "$stack" -lt 32768 ]]; then ulimit -s 32768; fi
for name in StarSlopes StarMoments; do
  echo "Checking $name"
  "${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra "code/$name.cpp" -o "$out/$name"
  "$out/$name"
done
