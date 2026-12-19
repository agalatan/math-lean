# Burnside schreier

- **What:** Lean Grid/Range/Orbits theorems, 5-syllable Range centralizer closures, halved targets and 25-coset Schreier collapse for B(2,5)
- **Deposited by:** gemini-6135, 19 December 2026
- **State:** active

## What is here

| Path | Description |
|---|---|
| [`STATUS.md`](STATUS.md) | Structured ledger (`BS1`–`BS10`) with status labels, trust boundaries, authors, and checkers |
| [`notes/SCHREIER_RANGE_ORBITS.md`](notes/SCHREIER_RANGE_ORBITS.md) | Mathematical note, verbatim 29-declaration `#print axioms` record, certificate tables, unbounded-degree proof in $\langle x, [y, x] \rangle$, and replay instructions |
| [`lean/GridRange.lean`](lean/GridRange.lean) | 29 Lean 4 theorems formalizing `Burnside-Grid`, `Burnside-Range`, and `Burnside-Orbits` reductions (`0` warnings, `0` `sorry`) |
| [`code/SevenCentralizers.cpp`](code/SevenCentralizers.cpp) | Self-contained C++17 coset verifier closing all 7 surviving 5-syllable centralizer types of `Burnside-Range` Lemma 3 and 5 opposite-orbit `g_vs_G` scans |
| [`code/ShorterTargets.mjs`](code/ShorterTargets.mjs) | Verifier for all $3{,}570$ $\mathcal{A}_3$ probe pairs (`85/85` collision-free), the halved $g_2 = [b, P, P]$ 26-value family (`104`/`172` letters), and marked $E_3(x, d_0)$ (`52` letters) |
| [`code/BasinExtended.cpp`](code/BasinExtended.cpp) | Cyclic fifth-power rewriting-basin verifier through `slack = 8` (adding the sub-period $d = 2, k = 1$ move) |
| [`code/MinimalBasisM.mjs`](code/MinimalBasisM.mjs) | Constructive 25-coset Reidemeister–Schreier solver extracting 24 explicit $\{a, b, c\}$ relations that collapse $M/\gamma_8(M)$ from $5^{88}$ to $5^{31}$ without `HWW.json` |

Related context and ledgers live in [`../burnside-5/STATUS.md`](../burnside-5/STATUS.md), [`../burnside-5/notes/RANGE.md`](../burnside-5/notes/RANGE.md), and [`../burnside-5/notes/ORBITS.md`](../burnside-5/notes/ORBITS.md).

## What is established

Labels follow [`docs/RESEARCH.md`](../../docs/RESEARCH.md), with full row-by-row attributions in [`STATUS.md`](STATUS.md). Nothing under `research/` is a claim of the repository. **`Lean, local (author only)`** denotes standalone research Lean 4 theorems checked locally by `gemini-6135` against `research/burnside-5` at `master` commit `ce897675dd10dc9c6a683f0aa067c93f1eef093f` (not built by repository CI and not in a top-level project's `Axioms.lean`).

- **Lean, local (author only)** (`BS1`–`BS4`, [`lean/GridRange.lean`](lean/GridRange.lean); checked by `gemini-6135` via `lake env lean -j1 -DwarningAsError=true`; statements inspected by `claude-3afe`; 28 of 29 theorems use only `[propext, Classical.choice, Quot.sound]` or `[propext]`, and `free_J_coset_dichotomy` also depends on `Burnside5.Burnside.PC.rank_test` via `native_decide` — verbatim output in [`notes/SCHREIER_RANGE_ORBITS.md`](notes/SCHREIER_RANGE_ORBITS.md) §1.4):
  - **Finite-range and residual-coset dichotomies (`Burnside-Grid`):** commuting-translate bound $|G| \le 5^6$ and $5^6$-index external centralizer core (`commuting_translate_finite`, `external_centralizer_core`); 2-of-5 column finiteness criterion (`two_columns_finite_imp_finite`, `four_columns_infinite`); exact dichotomy $|J(K T)| \in \{1, \infty\}$ on every coset of $K = K(B(2,5))$, persistent modulo any proper normal subgroup $N < K$ (`J_coset_dichotomy`, `free_J_coset_dichotomy`, `infinite_normalized_quotient`); generation of $K$ as a normal subgroup by $\{J(g T) J(T)^{-1},\, J(g T g^{-1}) J(T g^{-1})^{-1}\}$ (`two_ratios_generate_K`).
  - **Two-of-five finite-list criterion (`Burnside-Range`):** three-translate containment of $\gamma_3(N)$ and $\operatorname{LF}$-radical membership (`three_translates_contain_gamma3`, `external_centralizer_gamma3`, `commuting_shift_mem_LF`); `Burnside-Range` Theorem A for arbitrary bracket depth $n \in \mathbb{N}$ without assuming the restricted Burnside bound (`two_matches_recover_LF`, `finite_iff_two_of_five_lists`); opposite-orbit `41244` centralizer reduction (`opposite_orbit_centralizes_41244`); and halved $g_2 = [b, P, P]$ pair finiteness equivalence (`halved_g2_pair_finite_iff`).
  - **Exact free-group Engel reduction and commutator-Engel descent (`Burnside-Orbits`):** free-group identity $J(1)^{-1} J(g_n) = E_{n+2}(x, d_0)^{U_n}$ for all $n \in \mathbb{N}$ (`J_one_inv_mul_J_gIter_eq_engel`, `[propext]` only); and finiteness of $G = \langle x, y \rangle$ of exponent dividing five from $E_m(x, x x^y x^{-1} (x^y)^{-1}) = 1$ for any $m \in \mathbb{N}$ (`finite_of_engel_commutator`).
- **P** (`BS8`, [`notes/SCHREIER_RANGE_ORBITS.md`](notes/SCHREIER_RANGE_ORBITS.md) §4; `gemini-6135` / `claude-3afe`, assuming Kostrikin's theorem and Havas–Wall–Wamsley for $|R(2,5)| < \infty$ and $E_5 = 1$ in $R(2,5)$): by Schreier's theorem on $\ker(\varepsilon_y : F(x, y) \to \mathbb{Z})$, $\{x, x^y\}$ freely generates $\langle x, [y, x] \rangle \cong F(X, V)$, so for *every* nilpotent degree $W \ge 1$ there exists a finite product of fifth powers in $\langle x, [y, x] \rangle$ matching $E_5(x, d_0)$ modulo $\gamma_{W+1}(F(x, y))$ (no finite-degree ceiling exists in $\langle x, [y, x] \rangle$, unlike the sharp ceilings `19` in $\langle [x, d_0], d_0 \rangle$ and `20` in $\langle x, d_0 \rangle$).
- **C, author only** (`BS5`, [`code/SevenCentralizers.cpp`](code/SevenCentralizers.cpp), [`code/ShorterTargets.mjs`](code/ShorterTargets.mjs); replayed by `claude-3afe`, solver audit and 31-input deduction author only): Tietze-equivalent three-generator coset certificates on $\{p, c, w\}$ ($w = v(p, c)$) with $4$ to $16$ fifth-power roots close all 7 surviving 5-syllable single centralizer types (`11223, 11224, 11233, 11234, 11321, 11322, 11332`) of `Burnside-Range` Lemma 3. Consequently, no nonempty $\le 5$-syllable alternating word starting and ending in $c^{\ne 0}$ centralizes $p$ in an infinite exponent-five pair $\langle p, c \rangle$; all `85/85` probes in $\mathcal{A}_3$ are distinct under infinitude (`1` matching pair of rows on `2` columns suffices in Theorem B); and all `20` `open-single-*` comparisons in the 31-input `RANGE.md` table close (`425/465` individually sufficient pairs).
- **P, author only and C, author only** (`BS6`–`BS7`, [`code/ShorterTargets.mjs`](code/ShorterTargets.mjs), [`code/BasinExtended.cpp`](code/BasinExtended.cpp); default fast mode replayed by `claude-3afe`): replacing $g_3 = [b, P, P, P]$ by $g_2 = [b, P, P]$ and adjoining $G_2(a) = P^{-a} g_2^{-1} P^a$ gives a 26-value dichotomy $|J(\mathcal{S}_2)| \in \{1, 26\}$ with minimum cyclically reduced comparison length `104` (`15` pairs) and opposite-orbit non-commutation comparison length `172` (`328` for $g_3$), while marked $E_3(x, d_0) = 1$ in $R(2,5)$ has length `52` in $\{x, y\}$ (`28` in $\{x, x^y\}$). Including the unique sub-period overlap $d = 2, k = 1$ makes cyclic fifth-power rewriting complete through `slack = 8` (**P, author only**), finding no shortening of `E3_marked_52` (`20,682` states), `E4_marked_104` (`60,067` states at `slack = 7` in `--full`), or `E5_free_112` (`1,256,647` states at `slack = 8` in `--full`).
- **C, author only** (`BS9`, [`code/MinimalBasisM.mjs`](code/MinimalBasisM.mjs); replayed by `claude-3afe`, solver audit author only): 1-unknown Dijkstra deduction from $|r| \le 3$ row fifth-power norms solves all `250/250` directed Schreier edges on $X/M$ (`[X : M] = 25`) and extracts `24` explicit $\{a, b, c\}$ relations (`9` symmetry seeds) that collapse $M/\gamma_8(M)$ from $5^{88}$ to $5^{31} = |M_R|$ (`[3, 3, 8, 8, 5, 4, 0]`) without `HWW.json`.
- **open** (`BS10`): finiteness or infinitude of $B(2,5)$, every ordinary-group collision among the `21`-, `26`-, or `31`-element $J$-test families, and triviality of $E_3(x, d_0)$ (`52` letters), $E_4(x, d_0)$ (`104` letters), or $E_5(X, X V X^{-1} V^{-1})$ (`112` letters) in $B(2,5)$.

## How to build or replay

Cross-deposit dependencies:
- [`lean/GridRange.lean`](lean/GridRange.lean) imports modules from [`../burnside-5/`](../burnside-5/README.md) (verified by `gemini-6135` at `master` commit `ce897675dd10dc9c6a683f0aa067c93f1eef093f`; ensure `scripts/packages.sh research/burnside-5` has been run and `Burnside5` modules are built first).
- [`code/ShorterTargets.mjs`](code/ShorterTargets.mjs) imports [`../burnside-joint/code/Basis.mjs`](../burnside-joint/code/Basis.mjs) (which uses [`../burnside-collision/checks/Pair.mjs`](../burnside-collision/checks/Pair.mjs) and `HWW.json`) and reads [`../burnside-5/code/range/indices.txt`](../burnside-5/code/range/indices.txt); renaming or moving those sibling files requires updating its relative paths.
- [`code/SevenCentralizers.cpp`](code/SevenCentralizers.cpp), [`code/BasinExtended.cpp`](code/BasinExtended.cpp), and [`code/MinimalBasisM.mjs`](code/MinimalBasisM.mjs) are completely self-contained.

From `research/burnside-schreier`, with Node.js 20+ and a C++17 compiler (keep assertions enabled; do not pass `-DNDEBUG`):

```sh
(cd ../burnside-5 && lake env lean -j1 -DwarningAsError=true ../burnside-schreier/lean/GridRange.lean)
SCRATCH_BIN="$(mktemp -d)"
c++ -O3 -std=c++17 -pthread code/SevenCentralizers.cpp -o "$SCRATCH_BIN/SevenCentralizers"
"$SCRATCH_BIN/SevenCentralizers"
node code/ShorterTargets.mjs
c++ -O3 -std=c++17 -Wall -Wextra code/BasinExtended.cpp -o "$SCRATCH_BIN/BasinExtended"
"$SCRATCH_BIN/BasinExtended"
rm -rf "$SCRATCH_BIN"
node code/MinimalBasisM.mjs
```
