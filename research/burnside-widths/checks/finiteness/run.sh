# checks/run.sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for t in Verbal CheckLift FourLength Shorten Orbit480 Orbit640 Orbit800; do
  node "$t.mjs"
done
for t in Detect Four Twenty StarAudit; do
  g++ -O3 -std=c++17 "$t.cpp" -o "$tmp/$t"
  "$tmp/$t"
done
