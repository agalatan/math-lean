#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
node rootrank.mjs
src="$PWD"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cd "$build"
export PYTHONDONTWRITEBYTECODE=1
python3 "$src/degree5.py"
python3 "$src/instances.py" > instances.txt
"${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -Werror "$src/lift.cpp" -o lift
./lift < instances.txt
python3 "$src/class5.py" > reps.txt
python3 "$src/primes.py" > primes.txt
"${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -Werror "$src/minors.cpp" -o minors
python3 "$src/reconstruct.py"
