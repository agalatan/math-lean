# checks/Check.sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
scratch=$(mktemp -d)
trap 'rm -f "$scratch/Transitions.json"; rmdir "$scratch"' EXIT
cd "$scratch"
for f in Cosets Orbit Targets RowBasis Reflect Stabilizer Cyclic InnerTransport LiftAction Schreier Present VerifyEdges
do
  printf '\nRunning %s.mjs\n' "$f"
  node "$here/$f.mjs"
done
printf '\nAll checks passed.\n'
