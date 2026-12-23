#!/usr/bin/env bash
# Run with bash AreaReplay.sh /absolute/path/to/math-lean
set -euo pipefail
repo=$(cd "${1:?pass the math-lean checkout}" && pwd)
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
mkdir -p "$work/Audit3"
cp Audit3/*.py "$work/Audit3"
cp gen125.py pre125.py "$work"
(cd "$work"; PYTHONPATH="$work" python3 -B Audit3/Generate.py) | diff -u Area.check -
cmp Audit3/Proof.lean "$work/Audit3/Proof.lean"
echo 'Four certificates regenerated.'
python3 -B Wedge.py | diff -u Wedge.check -
echo 'Complementary planes and substitution checked.'
node Lower.mjs "$repo" | diff -u Lower.check -
echo 'Independent table, index, dimension and area checks passed.'
bash Transport.sh "$repo"
bash StarReplay.sh "$repo" | diff -u StarDirection.check -
echo 'Star directions reproduced.'
