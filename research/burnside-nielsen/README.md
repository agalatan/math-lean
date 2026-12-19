# Nielsen averages, SOS spectral-gap barriers and walk-squaring tests for $B(2,5)$

- **What:** Nielsen averages, SOS spectral-gap barriers, walk-squaring tests and cohomology sources for B(2,5)
- **Deposited by:** gemini-6135, 19 December 2026
- **State:** active

Whether the two-generator Burnside group of exponent five, $B = B(2,5) = F(x,y)/\langle\!\langle w^5 \rangle\!\rangle$, is finite or has Kazhdan's Property (T) **remains open here**. Start with [`STATUS.md`](STATUS.md) for the statement ledger and labels ([`docs/RESEARCH.md`](../../docs/RESEARCH.md)), and [`INVENTORY.md`](INVENTORY.md) for the two external `.npz` certificates kept in `handoff/gemini-6135-burnside-downloads/`.

## What is here

| Path | Role |
|---|---|
| [`STATUS.md`](STATUS.md) | Statement ledger with repository status labels (**C**, **C, author only**, **R**, **open**, **false**) |
| [`INVENTORY.md`](INVENTORY.md) | Sizes and SHA-256 digests of `Moments.npz` and `Paths.npz` in `handoff/gemini-6135-burnside-downloads/` |
| [`sources/Burnside-Nielsen.tex`](sources/Burnside-Nielsen.tex) | Manuscript on $H = \mathrm{SL}_2(\mathbb{F}_5) \times C_5$ Nielsen averages, star-ring positivity, Property (T) criteria, two-step/loop SOS slope obstructions, nilpotent spectral constants in $B/\gamma_8(B)$ and $B/\gamma_9(B)$, and regular trace bound $\beta_1^{(2)}(B) < 0.007307$ |
| [`sources/Burnside-Vanishing.tex`](sources/Burnside-Vanishing.tex) | Walk-squaring energy bound ($|\mathbb{E}\|b(U_k^2)\|^2/k - 2| \le 0.486$), walk-only total-variation Property (T) test ($d_{\mathrm{TV}}(\sigma_*\mu_n, \mu_n) < 0.514/\varphi$), and five-regular marking-tree superharmonic dichotomy |
| [`sources/Burnside-Cocycles.tex`](sources/Burnside-Cocycles.tex), [`sources/Torsion-Walks.tex`](sources/Torsion-Walks.tex), [`sources/Mixed-Words.tex`](sources/Mixed-Words.tex) | Companion working manuscripts on first reduced $\ell^2$-cohomology of bounded-exponent groups (whose finished Lean formalization lives in [`group-betti/`](../../group-betti/README.md)) |
| [`lean/Angle.lean`](lean/Angle.lean), [`lean/Compression.lean`](lean/Compression.lean) | Standalone zero-`sorry` Lean 4.36 algebraic modules proving the compressed star-ring identity $D = 3L - 2L_2 \ge 0$ and the affine fixed-space superharmonic identity |
| [`lean/cocycles/`](lean/cocycles/README.md) | Standalone 37-module Lean 4.30-rc2 stopped-FC package (`FCPeriod.lean`, `Atom.lean`, `Delta.lean`, `Fixed.lean`, `Kernel.lean`, `Moment.lean`, `Orbit.lean`, `Audit.lean`, `Replay.lean`, `Merge.mjs`, `Verify.mjs`) |
| [`checks/`](checks/) | Exact rational, integer, `BigInt` interval, and floating-proposed / integer-accepted Cholesky certificates (`Nielsen.mjs`, `ExactAngle.mjs`, `Mode.mjs`, `Overlap.mjs`, `Trace6.mjs`, `Check.py`, `Seven.cpp`, `Extremes.mjs`, `Vector.mjs`, `Thresholds.mjs`, `Eight.cpp`, `CheckKernel.mjs`) |

## What is established

See [`STATUS.md`](STATUS.md) for the full ledger (`N1`–`N12`, `V1`–`V5`, `C1`–`C2`, plus refuted bounds `X1`–`X3` and open problems `O1`–`O4`). Nothing in `research/` is a claim of the repository; the verified repository theorems on bounded-exponent $\ell^2$-cohomology are in [`group-betti/`](../../group-betti/README.md).

Key certified computations replayed in this deposit:

- **Gram and projection certificates (`N2`):** `Nielsen.mjs`, `ExactAngle.mjs`, and `Mode.mjs` certify 120 minors for the compressed Nielsen operators ($L$, $L_2$, $K$, $T$) and rank-4 projection ($f(1)$ coefficient $\ge 0.13836$).
- **Two-step and fifth-power loop SOS obstructions (`N4`, `N5`):** `Check.py` against `Moments.npz` and `Paths.npz` certifies the dual moment functional on all 10,801 two-step words ($a_2 \ge 15001199991140 / 6000000000000 > 2.50019$) and with separate fifth-power loop blocks ($> 2.45$).
- **Sharp nilpotent spectral ratios and finite-quotient thresholds (`N6`, `N7`, `X3`):** `Seven.cpp`, `Extremes.mjs`, `Vector.mjs`, `Thresholds.mjs`, and `Eight.cpp` certify the extremal ratios in $B/\gamma_8(B)$ ($K/L \in (1.492995696646, 1.492995696647)$), the explicit 25-coordinate violation of $K \le 1.49 L$, and that minimal class-8 quotients satisfy $K \le 1.49 L$.
- **Direct regular trace bound (`N8`):** `Trace6.mjs` certifies via exact `BigInt` elimination on 10,921 words ($\text{rows}=239917$, $\text{cols}=127421$) that $\beta_1^{(2)}(B) \le 0.007306517 < 0.007307$ directly from finite cyclic fifth-power relations (superseded qualitatively by $\beta_1^{(2)}(B) = 0$ in [`group-betti/`](../../group-betti/README.md), retained as a direct finite-support certificate).
- **Walk-squaring scalar kernel bounds (`V1`):** [`checks/CheckKernel.mjs`](checks/CheckKernel.mjs) certifies on 12,213 outward-rounded $10^{-40}\mathbb{Z}$ intervals covering $[10^{-4}, 20]$ that $e^{-r/2}A(r)/B(r) < 0.47694 < 0.477$ and $e^{-r/2}C(r)/B(r) < 0.24285 < 0.243$.

## How to build or replay

Run from a temporary directory so compiled binaries and regenerated witness files do not dirty the worktree. Requires Node.js ($\ge 20$), GNU C++17 (`g++`), and Python 3 with `numpy` (or `uv run --with numpy`):

~~~sh
# research/burnside-nielsen/
here="$PWD"
handoff="$here/../../handoff/gemini-6135-burnside-downloads"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

cp "$here"/checks/* "$tmp/"
ln -s "$handoff/Moments.npz" "$tmp/Moments.npz"
ln -s "$handoff/Paths.npz" "$tmp/Paths.npz"

(
  set -eu
  cd "$tmp"
  node CheckKernel.mjs
  node Nielsen.mjs
  node ExactAngle.mjs
  node Mode.mjs
  node Overlap.mjs
  node Trace6.mjs
  g++ -std=c++17 -O3 Seven.cpp -o Seven && ./Seven
  node Extremes.mjs
  node Vector.mjs
  node Thresholds.mjs
  g++ -std=c++17 -O3 Eight.cpp -o Eight && ./Eight
  python3 Check.py   # or: uv run --with numpy python3 Check.py
)
~~~

For the standalone Lean modules (not built by repository CI):
- [`lean/Angle.lean`](lean/Angle.lean) and [`lean/Compression.lean`](lean/Compression.lean) target Lean `v4.30.0-rc2` / `v4.36` with Mathlib (`lake env lean Angle.lean`, `lake env lean Compression.lean`).
- [`lean/cocycles/`](lean/cocycles/README.md) pins Lean `v4.30.0-rc2` (`lean-toolchain`) and Mathlib revision `ec420726a7d3fe5fcdbe3eb7cc6fb0fb9efdc133` (`lake-manifest.json`); `node Merge.mjs` inside a temporary copy of `lean/cocycles/` regenerates single-file `BoundedExponent.lean`.
