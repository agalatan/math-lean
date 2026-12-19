# Midpoint-descent modules, second-audit class-14 width bounds and class-18 barriers for $B(2,5)$

- **What:** Midpoint-descent Lean modules, second-audit class-14 width bounds, class-18 barriers and exact checks
- **Deposited by:** gemini-6135, 19 December 2026
- **State:** active

Whether the two-generator free Burnside group of exponent five, $B = B(2,5)$, is finite or infinite **remains open here**. This folder archives unimported companion manuscripts, standalone zero-`sorry` Lean 4 proof modules, `< 300 KB` Magnus/thin-product certificates, and exact C++17 / Node.js / Python verifiers complementing [`research/burnside-5/`](../burnside-5/README.md) and [`research/burnside-bridge/`](../burnside-bridge/README.md). Start with [`STATUS.md`](STATUS.md) for the statement ledger ([`docs/RESEARCH.md`](../../docs/RESEARCH.md)) and [`INVENTORY.md`](INVENTORY.md) for the external `> 300 KB` and binary certificates in `handoff/gemini-6135-burnside-downloads/`.

## What is here

| Path | Role |
|---|---|
| [`STATUS.md`](STATUS.md) | Statement ledger with repository status labels (**C**, **R**, **open**, **false**) |
| [`INVENTORY.md`](INVENTORY.md) | Sizes and SHA-256 digests of 18 large/binary certificates in `handoff/gemini-6135-burnside-downloads/` (`thin13..18`, `Burnside24.lean`, `Compact-13-24.json`, `Product-15-52.json`, `Product-16-52.json`, `Fifty-products.json`, `Seventeen-products.json`, `Eighteen-products.json`, `omega.txt.gz`, `*.bin.z`) |
| [`sources/Burnside-PositiveWords.tex`](sources/Burnside-PositiveWords.tex), [`sources/Burnside-SevenPairs.tex`](sources/Burnside-SevenPairs.tex) | Second-audit (*18 Dec 2026*) and first-audit positive-word Magnus width manuscripts: for width $\le 24$ products for the 50-letter target $Z$ in $N_{14}$, proves $n_N \ge 15$ when all five nonhorizontal lines occur ($n_N \ge 13$ and $n_N + n_H \ge 15$ in general), and $n_H \ge 7$ when $n_N = 15$ with 15 distinct quadratic cells on all five nonhorizontal lines |
| [`sources/PeriodTwo.tex`](sources/PeriodTwo.tex), [`sources/Barriers.tex`](sources/Barriers.tex) | Exact 22-step period-two identity in the shear orbit and conjugator-radius ($\ge 27$) / cyclic-length ($\ell_c \ge 119$) barriers for 31-root representations of `text100` in $C_5 * C_5$ |
| [`sources/Thin.tex`](sources/Thin.tex), [`sources/Higher.tex`](sources/Higher.tex), [`sources/Ten.tex`](sources/Ten.tex), [`sources/Eighteen.tex`](sources/Eighteen.tex), [`sources/Shifts.tex`](sources/Shifts.tex) | Thin fifth-power decompositions of the 100-letter relator `text100` through nilpotency class 18 (`167,320` fifth powers in `thin18.json.gz`), shift identities, and the characteristic-11 obstruction at degree 10 |
| [`lean/finiteness/`](lean/finiteness/) | 17 zero-`sorry` Lean 4.36.0 midpoint-descent, palindrome-step, verbal-collision, and shear-star modules (`BurnsideFiniteness.lean`, `PalindromeStep.lean`, `StarLiteral.lean`, `TwoSlopes.lean`, etc.) importing the original `Burnside.*` package from the `Burnside-Finiteness` archive |
| [`lean/magnus/`](lean/magnus/) | 30 updated second-audit `Burnside-PositiveWords` Lean modules plus standalone certificates (`Class14.lean`, `Product42.lean`, `Product46.lean`, `Product56.lean`, `Product64.lean`, `Product131.lean`, `SiteCosts.lean`, `Adjusted.lean`, `Exterior.lean`, `Scaling.lean`, `Affine.lean`, `JetDefect.lean`, `J1.lean`, `J1Ten.lean`) |
| [`checks/finiteness/`](checks/finiteness/) | 7 Node.js + 4 C++17 checks (`Verbal.mjs`, `CheckLift.mjs`, `FourLength.mjs`, `Shorten.mjs`, `Orbit480.mjs`, `Orbit640.mjs`, `Orbit800.mjs`, `Detect.cpp`, `Four.cpp`, `Twenty.cpp`, `StarAudit.cpp`) |
| [`checks/star-barrier/`](checks/star-barrier/) | Shear-orbit rank, period-two proof replay, degree-10 obstruction, and greedy beam search (`Check.sh`, `CheckPeriodTwo.mjs`, `DegreeTen.mjs`, `Eight.mjs`, `Orbit3.mjs`, `Beam.cpp`, `Search.sh`) |
| [`checks/barriers/`](checks/barriers/) | Exact 31-power radius and partial-product cyclic length barrier verifiers (`Radius.cpp`, `Length.cpp`, `Cover.mjs`, `CheckInputs.mjs`) |
| [`checks/class18/`](checks/class18/) | Verifiers for thin fifth-power decompositions through class 18 and characteristic-11 degree-10 obstructions (`CheckThin.mjs`, `CheckDeep.py`, `CheckHigher.py`, `Check17.py`, `Check18.py`, `Upper18.cpp`, `tiled.cpp`, `CheckShifts.mjs`, `ten/CheckTen.mjs`) |
| [`checks/magnus/`](checks/magnus/) | Standalone Magnus width and border/product checkers (`Primitive.mjs`, `AuditMagnus.mjs`, `Check14.mjs`, `Check41.mjs`, `Check42.mjs`, `Check46.mjs`, `Check-Border.mjs`, `auditfast.py`) |
| [`checks/engel-lie/`](checks/engel-lie/) | 16 zero-dependency Node.js runs (`verify-all.mjs`, `targets.mjs`, `graded.mjs`, `minimal/axes.mjs`, `rewriting/verify-*.mjs`, `engelpairs/*.mjs`, `recent/*.mjs`, `lie/check.mjs`, `primitive/*.mjs`, `functional/levels.mjs`) plus `Factor.mjs` and `word-omega.mjs` |
| [`data/`](data/) | 24 `< 300 KB` certificates: `thin10.json`–`thin12.json`, `J1.txt`, `J1-ten.txt`, `Companion.txt`, `Split-14.csv`, and 17 class 12–14 Magnus winding/defect/border/product JSONs |

## What is established

See [`STATUS.md`](STATUS.md) for the complete ledger (`W1`–`W10`, `X1`–`X2`, `O1`–`O4`). Nothing in `research/` is a claim of the repository.

## How to build or replay

Run from a temporary directory so compiled binaries and replay logs do not dirty the worktree. Requires Node.js ($\ge 20$) and a C++17 compiler (`g++`; on macOS Apple Clang, create a small `<bits/stdc++.h>` shim directory and pass `-I"$tmp/inc"` as shown below):

~~~sh
# research/burnside-widths/
here="$PWD"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# Portable <bits/stdc++.h> shim for macOS Apple Clang (harmless on Linux GCC)
mkdir -p "$tmp/inc/bits"
cat > "$tmp/inc/bits/stdc++.h" << 'EOF'
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <fstream>
#include <functional>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <queue>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>
EOF

# 1. Midpoint-descent & partition checks
cp -R "$here/checks/finiteness" "$tmp/finiteness"
(
  set -eu
  cd "$tmp/finiteness"
  for t in Verbal CheckLift FourLength Shorten Orbit480 Orbit640 Orbit800; do node "$t.mjs"; done
  for t in Detect Four Twenty StarAudit; do
    g++ -O3 -std=c++17 -I"$tmp/inc" "$t.cpp" -o "$tmp/$t" && "$tmp/$t"
  done
)

# 2. Shear-orbit & 22-step PeriodTwo proof
cp -R "$here/checks/star-barrier" "$tmp/star-barrier"
cp "$here/sources/PeriodTwo.tex" "$tmp/star-barrier/PeriodTwo.tex"
(cd "$tmp/star-barrier" && bash Check.sh)

# 3. 31-power radius (>= 27) and cyclic-length (>= 119) barriers
cp -R "$here/checks/barriers" "$tmp/barriers"
cp "$here/lean/magnus/Adjusted.lean" "$tmp/barriers/Adjusted.lean"
(
  set -eu
  cd "$tmp/barriers"
  node CheckInputs.mjs
  g++ -O3 -std=c++17 -I"$tmp/inc" Radius.cpp -o Radius && ./Radius
  g++ -O3 -std=c++17 -I"$tmp/inc" Length.cpp -o Length && ./Length
)

# 4. Thin fifth-power decompositions, shift checks & degree-10 char-11 obstruction
cp -R "$here/checks/class18" "$tmp/class18"
cp "$here"/data/thin1*.json "$tmp/class18/"
(
  set -eu
  cd "$tmp/class18"
  for k in 10 11 12; do node CheckThin.mjs "thin${k}.json" "$k"; done
  node CheckShifts.mjs
  cd ten && node CheckTen.mjs
)

# 5. Primitive Magnus check & 16-run Engel / Lie / 16-target verification
node "$here/checks/magnus/Primitive.mjs"
cp -R "$here/checks/engel-lie" "$tmp/engel-lie"
(cd "$tmp/engel-lie" && node verify-all.mjs)
~~~

To also replay `thin13.json`–`thin18.json.gz` from `handoff/gemini-6135-burnside-downloads/`, symlink `thin13.json`–`thin16.json` (and decompress `thin17.json.gz`, `thin18.json.gz`) into `$tmp/class18/` and run `CheckThin.mjs` (through degree 14), `CheckDeep.py`, `CheckHigher.py`, `Check17.py`, and `Check18.py` (with `Upper18.cpp` and `tiled.cpp` compiled via `g++ -O3 -std=c++17`).

The standalone Lean files in [`lean/finiteness/`](lean/finiteness/) and [`lean/magnus/`](lean/magnus/) target Lean `v4.36.0` (Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` for `lean/finiteness/`). Note that `lean/finiteness/` imports the original `Burnside.*` module namespace from the `Burnside-Finiteness` archive (whereas [`research/burnside-5/`](../burnside-5/README.md) renamed its integrated package to `Burnside5.*`, so a complete Lean replay of `lean/finiteness/` uses the original `Burnside-Finiteness` archive layout rather than the renamed `Burnside5.*` tree as-is).
