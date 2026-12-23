#!/usr/bin/env bash
# End-to-end deterministic unit & integration test runner for research/burnside-compute (gemini-a631, task #810).
# Compiles all C++17 binaries into a temporary directory (leaving zero build products in the repo)
# and runs:
#   1. C++ core unit tests for bbeam/hww34/central33 (tests/test_bbeam_core.cpp)
#   2. C++ core unit tests for c5bfs equivariance/cutoffs/table (tests/test_c5bfs_core.cpp)
#   3. Python verifier unit test suite under `python3 -O` (tests/test_verifier.py)
#   4. Python finiteness & research-gems unit test suite (tests/test_finiteness_and_gems.py)
#   5. Full CLI integration checks (MIRROR, COLLAPSE, BIDIR_EQ, c5bfs unconditional vs conditional)
set -euo pipefail

HERE="$(cd "$(dirname "$0")" && pwd)"
TMP="$(mktemp -d /tmp/burnside-compute-selftest.XXXXXX)"
trap 'rm -rf "$TMP"' EXIT

CXX="${CXX:-c++}"
echo "[1/5] Compiling & running C++ unit tests (test_bbeam_core & test_c5bfs_core) ..."
"$CXX" -O2 -std=c++17 -Wall -Wextra -Werror -pthread "$HERE/tests/test_bbeam_core.cpp" -o "$TMP/test_bbeam_core"
"$TMP/test_bbeam_core"

"$CXX" -O2 -std=c++17 -Wall -Wextra -Werror -pthread "$HERE/tests/test_c5bfs_core.cpp" -o "$TMP/test_c5bfs_core"
"$TMP/test_c5bfs_core"

echo "[2/5] Running Python verifier unit tests (13 tests under python3 -O) ..."
python3 -O -m unittest discover -s "$HERE/tests" -p "test_verifier.py" -v

echo "[3/5] Running Python finiteness & research-gems unit tests (9 suites) ..."
python3 -m unittest discover -s "$HERE/tests" -p "test_finiteness_and_gems.py" -v

echo "[4/5] Compiling production bbeam & c5bfs (-O3 -Wall -Wextra -Werror) and running integration proofs ..."
"$CXX" -O3 -std=c++17 -Wall -Wextra -Werror -pthread "$HERE/engine/bbeam.cpp" -o "$TMP/bbeam"
"$CXX" -O3 -std=c++17 -Wall -Wextra -Werror -pthread "$HERE/engine/c5bfs.cpp" -o "$TMP/c5bfs"

J1="aabAABaBBabAbbABababABABaBabAbABabbabABBAB"
# Verify both 2-path zero-drop MIRROR proof and direct 24-step COLLAPSE proof on J_1
"$TMP/bbeam" --class 3 --word "$J1" --beam 2000 --steps 32 --maxlen 56 --threads 4 > "$TMP/j1_mir.cert"
python3 -O "$HERE/verifier/verify_cert.py" --target "$J1" "$TMP/j1_mir.cert"

"$TMP/bbeam" --class 3 --no-mirror --word "$J1" --beam 2500 --steps 32 --maxlen 58 --threads 4 > "$TMP/j1_col.cert"
python3 -O "$HERE/verifier/verify_cert.py" --target "$J1" "$TMP/j1_col.cert"

# Verify c5bfs strict separation of SUCCESS-UNCONDITIONAL vs SUCCESS-CONDITIONAL-SHORT
printf "triv40 42 5000 abababababababababababababababababababab\n" > "$TMP/jobs.txt"
"$TMP/c5bfs" --mode unconditional --threads 2 --jobs "$TMP/jobs.txt" | grep -q "SUCCESS-UNCONDITIONAL"
"$TMP/c5bfs" --mode conditional --m 6 --threads 2 --jobs "$TMP/jobs.txt" | grep -q "SUCCESS-CONDITIONAL-SHORT"

echo "[5/5] Verifying dashboard snapshot renderer (local dry-run) ..."
python3 "$HERE/dashboard/dashboard.py" --hosts local --once >/dev/null

echo "=================================================================="
echo " ALL C++ & PYTHON UNIT + INTEGRATION TESTS PASSED!"
echo "=================================================================="
