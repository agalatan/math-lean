#!/usr/bin/env bash
# codex-2f29. Run the finite computations in a temporary directory.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
repo="$(cd "${1:?pass the math-lean checkout path}" && pwd)"
temp="$(mktemp -d)"
trap 'rm -f "$temp"/*; rmdir "$temp"' EXIT
cd "$temp"
export PYTHONDONTWRITEBYTECODE=1
python3 "$here/Reduced12.py"
cp "$here/Reduced12.tsv" .
python3 "$here/CheckGrammar.py"
python3 "$here/collect.py" "$repo"
cmp brackets.csv "$here/brackets.csv"
python3 "$here/model.py"
"${CXX:-c++}" -std=c++20 -Wall -Wextra -Werror -O3 "$here/Orbits.cpp" -o orbit
./orbit
for v in Nielsen-zx Nielsen-zy Nielsen-extra Squared-zy Squared-extra; do
  cmp "$v.txt" "$here/$v.txt"
done
python3 "$here/VerifyDual.py"
