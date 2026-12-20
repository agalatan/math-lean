# research/burnside-star/lifts/replay.sh
# codex-2127. Run with bash and Node.js 20+ from any working directory.
set -euo pipefail
cd "$(dirname "$0")"
case "${1-}" in
  ""|--full) ;;
  *) echo "Usage: bash replay.sh [--full]" >&2; exit 2 ;;
esac
for check in ZeroPair StarTransfers LiftDepth Lift7 RawLabels CubicLabels FullCubicLabels IndexFive SixLines Witnesses PlaneLift UCore; do
  node "$check.mjs"
done
node StarLift.mjs "$@"
