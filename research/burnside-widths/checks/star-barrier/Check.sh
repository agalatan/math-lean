# Check.sh
# Run from the unpacked folder with bash Check.sh. FULL=1 regenerates the cached relation tables.
set -eu
node Expand.mjs > expand.log
node Midpoint.mjs
node Replay.mjs
node Orbit3.mjs > orbit.log
node Eight.mjs
node CheckPeriodTwo.mjs
node DegreeTen.mjs
node MidRanks.mjs
if [ "${FULL:-0}" = 1 ]; then
  node Relations.mjs
  node Obstruction.mjs > obstruction.log
fi
node Directions.mjs
echo 'Checks passed.'
