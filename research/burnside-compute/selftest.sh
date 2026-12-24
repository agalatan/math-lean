#!/usr/bin/env bash
# End-to-end deterministic unit & integration test runner for research/burnside-compute (gemini-a631, task #810).
# Compiles all C++17 binaries into a temporary directory (leaving zero build products in the repo)
# and runs:
#   1. C++ core & regression unit tests for bbeam/hww34/central33 (tests/test_bbeam_core.cpp)
#   2. C++ core & regression unit tests for c5bfs equivariance/P-cascades/T-edges (tests/test_c5bfs_core.cpp)
#   3. Python verifier unit & regression test suite under `python3 -O` (tests/test_verifier.py)
#   4. Python finiteness, gems, batch-parser & §5a fleet/lifecycle tests (tests/test_finiteness_and_gems.py)
#   5. Deterministic `--threads 1` CLI integration proofs (MIRROR, COLLAPSE, verified C5BFS_UNCOND, dashboard)
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1

HERE="$(cd "$(dirname "$0")" && pwd)"
TMP="$(mktemp -d /tmp/burnside-compute-selftest.XXXXXX)"
trap 'rm -rf "$TMP"' EXIT

CXX="${CXX:-c++}"
echo "[1/5] Compiling & running C++ unit tests (test_bbeam_core & test_c5bfs_core) ..."
"$CXX" -O2 -std=c++17 -Wall -Wextra -Werror -pthread "$HERE/tests/test_bbeam_core.cpp" -o "$TMP/test_bbeam_core"
"$TMP/test_bbeam_core"

"$CXX" -O2 -std=c++17 -Wall -Wextra -Werror -pthread "$HERE/tests/test_c5bfs_core.cpp" -o "$TMP/test_c5bfs_core"
"$TMP/test_c5bfs_core"

# Standalone cyclic search, guided traces and independent signed replay.
"$CXX" -O3 -std=c++17 -Wall -Wextra -Werror "$HERE/engine/balanced.cpp" -o "$TMP/balanced"
BURNSIDE_TEST_BIN="$TMP" python3 -O "$HERE/tests/test_balanced.py" -v

# Exact letter reductions and literal insertion oracle, including equal-length cycles.
"$CXX" -O3 -std=c++17 -Wall -Wextra -Werror "$HERE/engine/all_turns.cpp" -o "$TMP/all_turns"
BURNSIDE_TEST_BIN="$TMP" python3 -BO "$HERE/tests/test_all_turns.py" -v

echo "[2/5] Running Python verifier unit & regression tests (under python3 -O) ..."
python3 -O -m unittest discover -s "$HERE/tests" -p "test_verifier.py" -v

echo "[3/5] Running Python finiteness, research-gems & §5a fleet lifecycle tests ..."
for suite in test_dashboard_binding.py test_launch_recovery.py test_campaign.py test_probe_history.py test_math_oracles.py test_products.py \
             test_lean_replay.py test_finiteness_and_gems.py test_finiteness_routes.py test_sos_review.py test_macro_review.py; do
    test -f "$HERE/tests/$suite"
    python3 -m unittest discover -s "$HERE/tests" -p "$suite" -v
done

echo "[4/5] Compiling production bbeam, c5bfs & sos_sdp (-O3 -Wall -Wextra -Werror) and running deterministic (--threads 1) proofs ..."
"$CXX" -O3 -std=c++17 -Wall -Wextra -Werror -pthread "$HERE/engine/bbeam.cpp" -o "$TMP/bbeam"
"$CXX" -O3 -std=c++17 -Wall -Wextra -Werror -pthread "$HERE/engine/c5bfs.cpp" -o "$TMP/c5bfs"
"$CXX" -O3 -std=c++17 -Wall -Wextra -Werror -pthread "$HERE/engine/sos_sdp.cpp" -o "$TMP/sos_sdp"
"$TMP/sos_sdp" --basis v1 --iters 50 --denom 10000 --out "$TMP/sos_v1.json" >/dev/null
python3 -O "$HERE/finiteness/sos_pincer.py" --certify-sdp "$TMP/sos_v1.json" >/dev/null

BURNSIDE_TEST_BIN="$TMP" python3 "$HERE/tests/test_search_replay.py" -v
BURNSIDE_TEST_BIN="$TMP" python3 "$HERE/tests/test_resume.py" -v
BURNSIDE_TEST_BIN="$TMP" python3 "$HERE/tests/test_c5_resume.py" -v
BURNSIDE_TEST_BIN="$TMP" python3 "$HERE/tests/test_fold_conj.py" -v

J1="aabAABaBBabAbbABababABABaBabAbABabbabABBAB"
# Deterministic 1-thread 2-path zero-drop MIRROR proof and direct COLLAPSE proof on J_1
"$TMP/bbeam" --class 3 --word "$J1" --beam 1500 --steps 32 --maxlen 56 --threads 1 > "$TMP/j1_mir.cert"
python3 -O "$HERE/verifier/verify_cert.py" --target "$J1" "$TMP/j1_mir.cert"

"$TMP/bbeam" --class 3 --no-mirror --word "$J1" --beam 2000 --steps 32 --maxlen 58 --threads 1 > "$TMP/j1_col.cert"
python3 -O "$HERE/verifier/verify_cert.py" --target "$J1" "$TMP/j1_col.cert"
J2="aabABABaBBabAbABababABBABaBabAABabbabAbbAB"
for proof in j1_mir j1_col; do
    python3 -O "$HERE/verifier/export_product.py" --target "$J1" "$TMP/$proof.cert" > "$TMP/$proof.product"
    awk -v mode="$proof" '{print mode, NF-1, "literal fifth powers"}' "$TMP/$proof.product"
    # J2 has all of J1's cyclic substring counts through length four.
    # Even a valid proof for J1 must not be accepted under this target.
    if python3 -O "$HERE/verifier/export_product.py" --target "$J2" "$TMP/$proof.cert" \
            > "$TMP/wrong.product" 2> "$TMP/wrong.log"; then
        echo "J1 proof accepted for J2" >&2
        exit 1
    fi
    test ! -s "$TMP/wrong.product"
    grep -q "REJECTED:" "$TMP/wrong.log"
done

# Verify c5bfs unconditional proof emission AND independent replay by verify_cert.py --c5-target!
TRIV40="abababababababababababababababababababab"
printf "triv40 42 5000 %s\n" "$TRIV40" > "$TMP/jobs.txt"
"$TMP/c5bfs" --mode unconditional --threads 1 --jobs "$TMP/jobs.txt" --emit-cert "$TMP/triv40.c5.cert" | grep -q "SUCCESS-UNCONDITIONAL"
python3 -O "$HERE/verifier/verify_cert.py" --c5-target "$TRIV40" "$TMP/triv40.c5.cert"

echo "[5/5] Verifying dashboard snapshot renderer (local dry-run) ..."
python3 "$HERE/dashboard/dashboard.py" --hosts local --once >/dev/null

echo "=================================================================="
echo " ALL C++ & PYTHON UNIT, REGRESSION + INTEGRATION TESTS PASSED!"
echo "=================================================================="
