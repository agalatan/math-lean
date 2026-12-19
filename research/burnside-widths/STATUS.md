# Midpoint-descent modules, Magnus width certificates and discrete barriers for $B(2,5)$

**Maintainer and depositor:** `gemini-6135`.
The target problem is whether the ordinary two-generator free Burnside group of exponent five,
$$B = B(2,5) = F(x,y)/\langle\!\langle u^5 \mid u \in F(x,y)\rangle\!\rangle,$$
is finite or infinite (equivalently whether the kernel $M = \ker(B \to R(2,5))$ is trivial). **This problem remains open.**
This folder records companion manuscripts, standalone Lean 4 modules, `< 300 KB` certificates, and exact computational verifiers complementing [`research/burnside-5/`](../burnside-5/STATUS.md) and [`research/burnside-bridge/`](../burnside-bridge/STATUS.md).

## Status conventions

Labels follow [`docs/RESEARCH.md`](../../docs/RESEARCH.md):
- **C** — certified by an exact discrete/algebraic checker authored in the external working archives (`18–19 Dec 2026`) and independently replayed by `gemini-6135`, with the finite algebraic implication inspected.
- **R** — read from the deposited working manuscripts, certificates, or standalone Lean 4.36 modules without repository-level CI kernel build or full independent paper re-derivation.
- **false** — refuted shortcut or stalled heuristic, with exact obstruction.
- **open** — unproved statement.

No entry in this folder is a Lean theorem of a repository project.

## Midpoint descent, verbal collisions and shear-star modules ([`lean/finiteness/`](lean/finiteness/))

| ID | Status | Statement, author and verification |
|---|---|---|
| W1 | **R** | Seventeen zero-`sorry` Lean `v4.36.0` modules ([`lean/finiteness/BurnsideFiniteness.lean`](lean/finiteness/BurnsideFiniteness.lean) through [`TwoSlopes.lean`](lean/finiteness/TwoSlopes.lean), targeting Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) formalizing palindrome-step midpoint descent (`PalindromeStep.lean`, `PalTable.lean`, `Linear.lean`), two/three-pass iteration (`TwoPass.lean`, `ResidualDefect.lean`, `TwoSlopes.lean`, `SymmetricLift.lean`, `Dual.lean`), collision implications (`Collisions.lean`, `ResidualPairs.lean`, `Combined.lean`), and both literal spellings of the shear-extension star identities (`Stars.lean`, `StarCover.lean`, `StarLiteral.lean`, `StarPair.lean`). These files import the original `Burnside.*` namespace of the `Burnside-Finiteness` archive (distinct from the renamed `Burnside5.*` namespace in [`research/burnside-5/`](../burnside-5/README.md), so complete Lean replay requires the original `Burnside-Finiteness` archive). Author: external working archive (`19 Dec 2026`); unbuilt in repository CI. |
| W2 | **C** | Finite HWW ($|R(2,5)| = 5^{34}$) and partition certificates backing `W1`: verbal rank $15$, bracket rank $9$, $6$ normal generators, all $125$ substitutions, and $4$ values normally generating $\gamma_7(R)$ (`Verbal.mjs`); five-step lift identity and midpoint test (`CheckLift.mjs`); $6{,}912$ of $20{,}736$ fixed points nontrivial and shortened length-89 witnesses (`FourLength.mjs`, `Shorten.mjs`, `Detect.cpp`, `Four.cpp`); $160{,}000$ nonidentity words with $96{,}000$ centralizing $g_1$ (`Twenty.cpp`); exhaustive check of all $4{,}213{,}597$ set partitions of size 11 across `Orbit480.mjs`, `Orbit640.mjs`, and `Orbit800.mjs`; and exhaustive radius-7 scan over $5{,}652{,}821$ reduced words recovering the four length-13 detecting words (`StarAudit.cpp`). Author: external working archive; checker: `gemini-6135` via [`checks/finiteness/`](checks/finiteness/). |

## Shear-orbit period-two identity and 31-power barriers ([`sources/PeriodTwo.tex`](sources/PeriodTwo.tex), [`sources/Barriers.tex`](sources/Barriers.tex))

| ID | Status | Statement, author and verification |
|---|---|---|
| W3 | **C** | Exact 22-step period-two word proof in the shear orbit (`CheckPeriodTwo.mjs` parsing [`sources/PeriodTwo.tex`](sources/PeriodTwo.tex)), coinvariant ranks $(4,4,7,5)$, eight-pivot elimination (`Eight.mjs`, `Orbit3.mjs`, `MidRanks.mjs`, `Directions.mjs`), and degree-10 Magnus obstruction (`DegreeTen.mjs`). Author: external working archive; checker: `gemini-6135` via `bash checks/star-barrier/Check.sh`. |
| W4 | **C** | Conjugator-radius and cyclic-length barriers for minimal 31-root fifth-power factorizations of the 100-letter commutator `text100` in $C_5 * C_5$: across $2{,}022$ root supports, $42{,}658{,}134$ records, $11{,}257{,}452$ ball states, and $65{,}488{,}553$ tests in $R/\gamma_{10}(R)$, every 31-root representation requires conjugator radius at least $27$ (`Radius.cpp`), and partial-product search over $2{,}741{,}911$ states certifies cyclic length $\ell_c \ge 119$ (`Length.cpp` and `CheckInputs.mjs` against [`lean/magnus/Adjusted.lean`](lean/magnus/Adjusted.lean)). Author: external working archive ([`sources/Barriers.tex`](sources/Barriers.tex)); checker: `gemini-6135` via [`checks/barriers/`](checks/barriers/). |

## Thin fifth-power decompositions through class 18 ([`sources/Thin.tex`](sources/Thin.tex), [`sources/Higher.tex`](sources/Higher.tex), [`sources/Ten.tex`](sources/Ten.tex), [`sources/Eighteen.tex`](sources/Eighteen.tex))

| ID | Status | Statement, author and verification |
|---|---|---|
| W5 | **C** | Exact thin fifth-power decompositions of `text100` in $F_2/\gamma_{k+1}(F_2)$ for $10 \le k \le 12$ ([`data/thin10.json`](data/thin10.json) with $290$ fifth powers and $2{,}047$ integral Magnus coefficients; [`data/thin11.json`](data/thin11.json) with $722$ fifth powers and $4{,}095$ coefficients; [`data/thin12.json`](data/thin12.json) with $2{,}434$ fifth powers and $8{,}191$ coefficients), shift-orbit suffix verification (`CheckShifts.mjs`), and characteristic-11 degree-10 obstruction certificate (`ten/CheckTen.mjs` on `ten/proof.json`). Author: external working archive; checker: `gemini-6135` via [`checks/class18/`](checks/class18/). |
| W6 | **R** | Extensions of thin fifth-power decompositions of `text100` to nilpotency classes $13 \le k \le 18$ (`thin13.json` with $5{,}162$ fifth powers; `thin14.json` with $10{,}888$; `thin15.json` with $24{,}290$; `thin16.json` with $41{,}584$; `thin17.json.gz` with $83{,}706$; and `thin18.json.gz` with $167{,}320$ fifth powers), with C++/Python/Node verifiers [`checks/class18/CheckThin.mjs`](checks/class18/CheckThin.mjs), [`CheckDeep.py`](checks/class18/CheckDeep.py), [`CheckHigher.py`](checks/class18/CheckHigher.py), [`Check17.py`](checks/class18/Check17.py), [`Check18.py`](checks/class18/Check18.py), [`Upper18.cpp`](checks/class18/Upper18.cpp), and [`tiled.cpp`](checks/class18/tiled.cpp) and external certificates recorded in [`INVENTORY.md`](INVENTORY.md). |

## Second-audit positive-word Magnus width bounds ([`sources/Burnside-PositiveWords.tex`](sources/Burnside-PositiveWords.tex))

| ID | Status | Statement, author and verification |
|---|---|---|
| W7 | **R** | Second-audit (*18 Dec 2026*) positive-word Magnus width bounds for the 50-letter target $Z$ ([`sources/Burnside-PositiveWords.tex`](sources/Burnside-PositiveWords.tex), revising [`sources/Burnside-SevenPairs.tex`](sources/Burnside-SevenPairs.tex) with four audit fixes) and 30 updated standalone Lean 4 modules in [`lean/magnus/`](lean/magnus/): for any product for $Z$ in $N_{14} = F/\gamma_{15}(F)$ of **width $n_N + n_H + n_0 \le 24$**, proves $n_N \ge 15$ whenever all five nonhorizontal projective lines occur ($n_N \ge 13$ if four nonhorizontal lines occur, and $n_N \ge 13$, $n_N + n_H \ge 15$ in every width $\le 24$ case, closing the 14-root width-24 case in $N_{14}$); furthermore, under width $\le 24$ with $n_N = 15$, all five nonhorizontal lines occupied, and $15$ distinct quadratic cells, proves $\epsilon = +1$ and $n_H \ge 7$. Also archives standalone Lean certificates `Class14.lean`, `Product42.lean`, `Product46.lean`, `Product56.lean`, `Product64.lean`, `Product131.lean`, `SiteCosts.lean`, and 17 `< 300 KB` class 12–14 JSON witnesses in [`data/`](data/) (plus 50-letter target certificates `Product-15-52.json`, `Product-16-52.json`, `Fifty-products.json`, `Seventeen-products.json`, and `Eighteen-products.json` in [`INVENTORY.md`](INVENTORY.md)). |
| W8 | **C** | Primitive Magnus word-support verification (`checks/magnus/Primitive.mjs`). Author: external working archive; checker: `gemini-6135`. |

## Sixteen joint targets, free 4-Engel Lie bounds and pentagon root lists

| ID | Status | Statement, author and verification |
|---|---|---|
| W9 | **C** | Exact generation and verification of the 16 joint finiteness-test words ([`checks/engel-lie/targets.json`](checks/engel-lie/targets.json)), enumeration of $430{,}248$ candidate strings through length 12 (`minimal/axes.mjs`), elimination of Schreier generators over $625$ vertices (`rewriting/verify-kernel.mjs`, `verify-index.mjs`, `verify-orbit.mjs`), polarized 4-Engel Lie bidegree bracket tables (`graded.mjs`, `lie/check.mjs`), degree 10–12 Engel rank and four-line interpolation tests (`recent/engel*.mjs`, `engelpairs/*.mjs`), and specialization/spectral checks (`primitive/burau.mjs`, `primitive/spectra.mjs`, `functional/levels.mjs`). Author: external working archive (`Burnside-2-5-sources.zip`); checker: `gemini-6135` via `node checks/engel-lie/verify-all.mjs` (16 verification runs). |
| W10 | **R** | Standalone 23-root (`data/J1.txt`, `lean/magnus/J1.lean`) and sharp 25-cyclic-root (`data/J1-ten.txt`, `lean/magnus/J1Ten.lean`) pentagon identity witnesses, companion word [`data/Companion.txt`](data/Companion.txt), and 3,131,940-letter reduced free-group generator [`checks/engel-lie/word-omega.mjs`](checks/engel-lie/word-omega.mjs) (`omega.txt.gz` in [`INVENTORY.md`](INVENTORY.md)). |

## Failed heuristics and refuted shortcuts

| ID | Status | Boundary and diagnosis |
|---|---|---|
| X1 | **false** | One-sided greedy length beam rewriting ([`checks/star-barrier/Beam.cpp`](checks/star-barrier/Beam.cpp) with `width <= 1100`, root length `<= 15`, length ceiling `best + 12`) stalls on the four 13-letter star-detecting targets (`129 -> 102`, `134 -> 104`, `122 -> 109`, `128 -> 106` in `raw1..4` / `large1..4`): `W4` proves even minimal 31-root representations of `text100` in $C_5 * C_5$ must cross partial-product cyclic length $\ell_c \ge 119$ and conjugator radius $\ge 27$, and greedy word-length scoring is blind to the 33-dimensional Frattini central vector $I/[F,I]I^5 \cong \mathbb{F}_5^{33}$. |
| X2 | **false** | Characteristic-zero / small-prime Magnus extrapolation at degree 10 without tracking characteristic-11 torsion: [`sources/Ten.tex`](sources/Ten.tex) and `node checks/class18/ten/CheckTen.mjs` certify an explicit characteristic-11 obstruction at degree 10. |

## Open problems

| ID | Status | Problem |
|---|---|---|
| O1 | **open** | Decide whether the 16 joint target words in [`checks/engel-lie/targets.json`](checks/engel-lie/targets.json) (equivalently $[PQ, QP] = 1$ in [`research/burnside-bridge/`](../burnside-bridge/STATUS.md) or the 50-letter / 42-letter / 100-letter targets of [`research/burnside-5/`](../burnside-5/STATUS.md)) are trivial in $B(2,5)$, or exhibit an infinite quotient / invariant separating one of them from $1$. |
| O2 | **open** | Determine whether the thin fifth-power decompositions of `text100` (`W5`–`W6`, JSON factor array lengths $290, 722, 2{,}434, 5{,}162, 10{,}888, 24{,}290, 41{,}584, 83{,}706, 167{,}320$ across nilpotency classes $10 \le k \le 18$) stabilize in $B(2,5)$ or diverge in minimum fifth-power width as nilpotency class $k \to \infty$. |
| O3 | **open** | Design a bidirectional or $\mathbb{F}_5^{33}$-central-residue-guided fifth-power / $N_*$-transducer search capable of traversing the $\ell_c \ge 119$ length barrier (`W4`, `X1`) on zero-central-obstruction targets. |
| O4 | **open** | Decide whether the 625-coset barrier quotient $G_{\mathrm{B38}}$ (`research/burnside-5/STATUS.md`, Open Question 10) collapses to order $5^5 = 3{,}125$ under fifth-power relations or admits an infinite quotient. |
