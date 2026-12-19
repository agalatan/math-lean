# Thirteen-Factor Necessity for the $S29$ Subgroup Pair, Torsion-Free Perfect-Derived Barriers, Level-One $\mathbb{Z}$-Perfectness, and Affirmative Closure of `B38` (Open Problem 10)

`gemini-6135` · [Task #120](https://github.com/agalatan/math-lean/issues/120) (Refs [#6](https://github.com/agalatan/math-lean/issues/6), [#48](https://github.com/agalatan/math-lean/issues/48), [#57](https://github.com/agalatan/math-lean/issues/57), [#103](https://github.com/agalatan/math-lean/issues/103), [#109](https://github.com/agalatan/math-lean/issues/109), [#112](https://github.com/agalatan/math-lean/issues/112)) · 19 December 2026

> **Scope and Neutrality Caveat:** Nothing under `research/` is a claim of the repository; repository CI does not compile Lean files or run executables here. Finiteness and infinitude of $B(2,5) = \langle x, y \mid u^5 = 1 \rangle$ both remain **open**. In particular: (i) the 13-factor lower bound ($m \ge 13$) and low-degree constructive integral decompositions for $W_1^a W_2^b Z$ establish sharp nilpotent-stage obstructions and phase transitions without proving existence or nonexistence of an exact fifth-power product in $F(x, y)$; and (ii) the `25`-coset pure-Felsch collapse of $G_{B38}$ at $L = 3$ proves the universal-group implication $[q_1 q_0^{-1}, q_0 q_1 q_3^{-1} q_0] = 1 \implies [q_0, q_1] = 1$ ([`../burnside-5/STATUS.md`](../../burnside-5/STATUS.md) Open Problem 10), making the first coordinate alone sufficient for `B35`, while establishing `FirstCoordinate.Equation` at the `B35` Engel input (Open Problem 9) and deciding $G_{\mathrm{tw2}}^{\pm}$ (`20 + 20` Range pairs) or $B(2,5)$ (Open Problem 1) remain **open**.

---

## 1. Torsion-Free Perfect-Derived Barriers, Companion Relation $W_1$, and `B38` Relative-Index Reduction in Lean 4 (`BS15`)

**Status:** **`Lean, local (author only)`** ([`lean/DerivedPerfectAndPalindromes.lean`](../lean/DerivedPerfectAndPalindromes.lean); 29 public `theorem` declarations, `0` warnings under `-DwarningAsError=true`, `0` `sorry`; checked locally by `gemini-6135` via `(cd research/burnside-5 && lake env lean -j1 -s 131072 -DwarningAsError=true ../burnside-schreier/lean/DerivedPerfectAndPalindromes.lean)` against `research/burnside-5` at `eba6ef07a70035d14df78c0bb55199a06f5ba986`).

### 1.1 Torsion-free perfect-subgroup and perfect-derived solvable quotient barrier

Unlike `solvable_hom_kills_K` in [`lean/ResidualBarriers.lean`](../lean/ResidualBarriers.lean) (which assumes `G` is a finitely generated torsion group), the first seven theorems of [`lean/DerivedPerfectAndPalindromes.lean`](../lean/DerivedPerfectAndPalindromes.lean) require **zero** torsion, bounded-exponent, or finite-generation hypothesis on `G`:

- **`map_le_derivedSeries_of_commutator_self` & `perfect_le_ker_of_isSolvable`:** For *any* group `G : Type u`, any subgroup `P : Subgroup G` satisfying `⁅P, P⁆ = P`, and any homomorphism `f : G →* S`, induction on `n : ℕ` using `Subgroup.map_commutator` gives `P.map f ≤ Subgroup.derivedSeries S n` for all `n`. Consequently, whenever `[Group.IsSolvable S]` holds, `P ≤ f.ker`.
- **`isPerfect_iff_commutator_self` & `isPerfect_le_ker_of_isSolvable`:** `Group.IsPerfect P` (as a standalone subtype group) is equivalent to `⁅P, P⁆ = P` inside `G`, yielding `P ≤ f.ker` for every `f : G →* S` into a solvable group.
- **`commutator_self_normal_of_normal`, `derived_perfect_commute_of_isSolvable`, & `derived_perfect_finite_range_card_dvd`:** If `D : Subgroup G` is normal (`[D.Normal]`), then `⁅D, D⁆` is normal in `G` (via `Subgroup.commutator_normal D D`). When `⁅⁅D, D⁆, ⁅D, D⁆⁆ = ⁅D, D⁆` (i.e., $H_1(D'; \mathbb{Z}) = 0$, as certified over $\mathbb{Z}$ for the 7-relator Level-1 groups $G_1$ in §3.1), every homomorphism `f : G →* S` into a solvable group kills `⁅D, D⁆`, makes `f d₁` and `f d₂` commute for all `d₁, d₂ ∈ D`, and — when `D.index ≠ 0` and `(⁅D, D⁆).relIndex D ≠ 0` — forces `Finite f.range` with `Nat.card f.range ∣ (⁅D, D⁆).relIndex D * D.index`.

### 1.2 Companion centered relation $W_1 = [p, y^{-1}, y, p]$, finiteness equivalence, and $S29$ subgroup bounds

For $p = \operatorname{pMark}(x, y) := y^{(y^x)}$ (`cj y (cj y x)`) and $L = \operatorname{LSub}(x, y) := \langle p, y \rangle$, [`lean/DerivedPerfectAndPalindromes.lean`](../lean/DerivedPerfectAndPalindromes.lean) formalizes the companion centered word
$$
W_1(x, y) := \operatorname{Centered.D}(p, y) = [p, y^{-1}, y, p]
$$
alongside the 48-letter palindrome commutator $W_2(x, y) := [p y p, y^{-1} p y^{-1}]$ (`S28`–`S29`):

- **Exact 64-letter cyclic / 72-letter reduced spelling (`w1Cyc_spelling`, `W1_eq_conj_w1Cyc`):** Conjugating $W_1(x, y)$ by $(x^{-1} y x y)^{-1}$ yields the exact 64-letter cyclically reduced word `w1Cyc x y` (`[propext, Classical.choice, Quot.sound]` only).
- **Zero-inverse PC normal-form finite-marking vanishing (`W1_finite_mark`, `W2_finite_mark`):** Instead of nested `invPC` calls inside `cm`, we exhibit explicit normal-form witnesses `c1PC`, `c2PC`, `w0PC..w2PC` in $R(2,5)$ verified by `decide +kernel`, proving `W1 (ofGen 0) (ofGen 1) = 1` and `W2 (ofGen 0) (ofGen 1) = 1` in `PC.Q` using **`[propext]` alone**.
- **Three-way finiteness equivalence & single-element residual generation (`finite_LSub_of_W1_eq_one`, `finite_of_W1_eq_one`, `finite_pair_iff_W1`, `finite_of_W2_eq_one`, `W1_eq_one_iff_W2_eq_one`, `W1_and_W2_mem_K`, `finite_quotient_W1`, `W1_normalClosure_eq_K`, `W1_internal_normalClosure`, `free_finite_iff_W1_and_W2`):** In any group `G` of exponent dividing five (`Five G`), `Finite ⟨x, y⟩ ↔ W1 x y = 1 ↔ W2 x y = 1` (using `Centered.class_four` for $W_1 = 1 \implies \gamma_5(L) = 1 \implies \operatorname{Finite} L$, then `Short.from_twice_adjacent` for $\operatorname{Finite} L \implies \operatorname{Finite}\langle x, y \rangle$, and `Single.finite_of_palindrome` for $W_2 = 1 \implies \operatorname{Finite} L$). When `⟨x, y⟩ = ⊤`, $W_1(x, y)$ normally generates $K(G)$ both in $G$ and internally inside $K(G)$ (`normalClosure {⟨W1 x y, _⟩} = ⊤` in `K G`).
- **Subgroup residual sandwich and fifth-layer infinitude test (`W1_and_W2_mem_LSub`, `LSub_W1_normalClosure_bounds`, `infinite_of_W1_pow_mul_W2_pow_not_mem_lcs4`):** Inside $L = \langle p, y \rangle$ (when $\langle x, y \rangle = G$), letting $N_1 = \langle\langle W_1 \rangle\rangle_L \trianglelefteq L$, Lean proves:
  $$
  \gamma_5(L) \le N_1 \qquad\text{and}\qquad K(L) \le N_1 \le L \cap K(G),
  $$
  and for arbitrary $H$ with `Five H` and $a, b \in \mathbb{Z}$, $W_1(x, y)^a W_2(x, y)^b \notin \gamma_5(\langle p, y \rangle)$ implies $\neg\operatorname{Finite}\langle x, y \rangle$.

### 1.3 Conditional Lean 4 reduction of `B38` / Open Problem 10 to row relative finite index

For $q, v \in G$ in any group with `Five G`, define the two-generator row subgroup
$$
\operatorname{b38Sub}(q, v) := \langle q^v q^{-1},\, q q^v (q^{v^3})^{-1} q \rangle \le \operatorname{Normalizer.N}(v, q).
$$
All three theorems in `section FirstCoordinateReduction` use **`[propext, Classical.choice, Quot.sound]` only**:

- **`b38Sub_finite_of_test`:** Under `FirstCoordinate.Test q v`, the two generators of `b38Sub q v` commute and have order dividing five, so `Finite (b38Sub q v)` holds via `CommGroup.finite_of_fg_isMulTorsion`.
- **`b38_commute_and_finite_of_relIndex`:** Under `FirstCoordinate.Test q v` and `(b38Sub q v).IsFiniteRelIndex (Normalizer.N v q)` (which expresses finiteness of the relative index $[D : H]$, satisfied via the stronger upper bound $[D : H] \le 25$ certified at $L = 3$ by `TwistCosetProbe --b38` in §3.2), pulling back to $K_0 = \langle q, v \rangle$ and combining `Normalizer.finiteN` with `FirstResidual.finite_row` yields both `Commute q (cj q v)` ($[q_0, q_1] = 1$) and `Finite (closure {q, v})`.
- **`b38_equation_finite_of_relIndex`:** Under `FirstCoordinate.Equation x y` and relative finite index at $(q, v) = ((y x^2)^2 x^2, x^2)$, inverting the marking via $x = v^3$ and $y = (q v^{-1})^3 v^{-1}$ proves `closure {x, y} = closure {q, v}` and hence `Finite (closure {x, y})`.

### 1.4 Verbatim `#print axioms` record for `lean/DerivedPerfectAndPalindromes.lean`

Of the 29 public theorems: `4` use `[propext]` alone, `13` use `[propext, Classical.choice, Quot.sound]` alone, `4` additionally use `Axis.passA` and `Axis.passB`, and `8` additionally use `Axis.passA`, `Axis.passB`, and `PC.rank_test` (all pre-existing `native_decide` facts in [`research/burnside-5/axioms/native.txt`](../../burnside-5/axioms/native.txt)):

```text
'Burnside5.Burnside.DerivedPerfectAndPalindromes.map_le_derivedSeries_of_commutator_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.DerivedPerfectAndPalindromes.perfect_le_ker_of_isSolvable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.DerivedPerfectAndPalindromes.isPerfect_iff_commutator_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.DerivedPerfectAndPalindromes.isPerfect_le_ker_of_isSolvable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.DerivedPerfectAndPalindromes.commutator_self_normal_of_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.DerivedPerfectAndPalindromes.derived_perfect_commute_of_isSolvable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.DerivedPerfectAndPalindromes.derived_perfect_finite_range_card_dvd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.DerivedPerfectAndPalindromes.w1Cyc_spelling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.DerivedPerfectAndPalindromes.W1_eq_conj_w1Cyc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.DerivedPerfectAndPalindromes.map_W1' depends on axioms: [propext]
'Burnside5.Burnside.DerivedPerfectAndPalindromes.map_W2' depends on axioms: [propext]
'Burnside5.Burnside.DerivedPerfectAndPalindromes.finite_LSub_of_W1_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Axis.passA._native.native_decide.ax_1_1,
 Axis.passB._native.native_decide.ax_1_1]
'Burnside5.Burnside.DerivedPerfectAndPalindromes.finite_of_W1_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Axis.passA._native.native_decide.ax_1_1,
 Axis.passB._native.native_decide.ax_1_1]
'Burnside5.Burnside.DerivedPerfectAndPalindromes.W1_finite_mark' depends on axioms: [propext]
'Burnside5.Burnside.DerivedPerfectAndPalindromes.finite_pair_iff_W1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Axis.passA._native.native_decide.ax_1_1,
 Axis.passB._native.native_decide.ax_1_1,
 PC.rank_test._native.native_decide.ax_1_1]
'Burnside5.Burnside.DerivedPerfectAndPalindromes.finite_of_W2_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Axis.passA._native.native_decide.ax_1_1,
 Axis.passB._native.native_decide.ax_1_1]
'Burnside5.Burnside.DerivedPerfectAndPalindromes.W2_finite_mark' depends on axioms: [propext]
'Burnside5.Burnside.DerivedPerfectAndPalindromes.W1_eq_one_iff_W2_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Axis.passA._native.native_decide.ax_1_1,
 Axis.passB._native.native_decide.ax_1_1,
 PC.rank_test._native.native_decide.ax_1_1]
'Burnside5.Burnside.DerivedPerfectAndPalindromes.W1_and_W2_mem_K' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Axis.passA._native.native_decide.ax_1_1,
 Axis.passB._native.native_decide.ax_1_1,
 PC.rank_test._native.native_decide.ax_1_1]
'Burnside5.Burnside.DerivedPerfectAndPalindromes.finite_quotient_W1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Axis.passA._native.native_decide.ax_1_1,
 Axis.passB._native.native_decide.ax_1_1]
'Burnside5.Burnside.DerivedPerfectAndPalindromes.W1_normalClosure_eq_K' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Axis.passA._native.native_decide.ax_1_1,
 Axis.passB._native.native_decide.ax_1_1,
 PC.rank_test._native.native_decide.ax_1_1]
'Burnside5.Burnside.DerivedPerfectAndPalindromes.W1_internal_normalClosure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Axis.passA._native.native_decide.ax_1_1,
 Axis.passB._native.native_decide.ax_1_1,
 PC.rank_test._native.native_decide.ax_1_1]
'Burnside5.Burnside.DerivedPerfectAndPalindromes.W1_and_W2_mem_LSub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.DerivedPerfectAndPalindromes.LSub_W1_normalClosure_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Axis.passA._native.native_decide.ax_1_1,
 Axis.passB._native.native_decide.ax_1_1,
 PC.rank_test._native.native_decide.ax_1_1]
'Burnside5.Burnside.DerivedPerfectAndPalindromes.infinite_of_W1_pow_mul_W2_pow_not_mem_lcs4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Axis.passA._native.native_decide.ax_1_1,
 Axis.passB._native.native_decide.ax_1_1,
 PC.rank_test._native.native_decide.ax_1_1]
'Burnside5.Burnside.DerivedPerfectAndPalindromes.free_finite_iff_W1_and_W2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Axis.passA._native.native_decide.ax_1_1,
 Axis.passB._native.native_decide.ax_1_1,
 PC.rank_test._native.native_decide.ax_1_1]
'Burnside5.Burnside.DerivedPerfectAndPalindromes.b38Sub_finite_of_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.DerivedPerfectAndPalindromes.b38_commute_and_finite_of_relIndex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.DerivedPerfectAndPalindromes.b38_equation_finite_of_relIndex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

---

## 2. Unconditional Thirteen-Factor Necessity ($m \ge 13$) and Low-Degree Integral Fifth-Power Phase Transition (`BS16`)

**Status:** **`P, author only and C, author only`** ([`code/PairWidthTwelve.cpp`](../code/PairWidthTwelve.cpp); extends `S30`–`S32` of [`../burnside-5/notes/PAIRWIDTH.md`](../../burnside-5/notes/PAIRWIDTH.md), Refs #48, #109, #112).

### 2.1 Degree-by-degree projective-line phase transition and explicit integral ($\mathbb{Z}$) fifth-power products

Before proving the $m \ge 13$ lower bound with arbitrary $Z \in \gamma_5(P)$, Part 1 of [`code/PairWidthTwelve.cpp`](../code/PairWidthTwelve.cpp) computes the exact **mod-$5$ Magnus** minimum projective-line support $\mathrm{min\_lines} \in \{0, \dots, 6\}$ at degrees $n = 6..11$ (over $g_t = x y^t$, $t \in \{0..4\}$, and $g_v = y$, both with and without zero-vector roots $z$) and constructs exact **integral** ($\mathbb{Z}$) fifth-power decompositions $T \equiv \prod_{i=1}^{m_{\mathbb{Z}}} w_i^5 \pmod{\gamma_{n+1}(F(x, y))}$ ($Z = 1$) through degree $n = 9$ (checked across all $2^{n+1} - 1$ noncommutative monomials in $\mathbb{Z}\langle\langle X, Y \rangle\rangle / I^{n+1}$ via `__int128` Magnus arithmetic; constructive integral lifts stop at degree $9$):

| Nilpotent stage $F / \gamma_{n+1}(F)$ | Mod-$5$ $\mathrm{min\_lines}(W_1, W_2, W_1^{-2} W_2)$ | $W_1, W_2$ $(m_{\mathbb{F}_5}, m_{\mathbb{Z}})$ | $W_1^{-2} W_2$ $(m_{\mathbb{F}_5}, m_{\mathbb{Z}})$ | Line support / witnesses ($D = [x, y]$) |
|---|---|---|---|---|
| $n = 6$ ($\bmod\,\gamma_7(F)$) | $(1, 1, 0)$ | $(2, 3)$ | $(0, 1)$ | Single vertical line `v` (`0` mod-$5$ lines for $W_1^{-2} W_2$) |
| $n = 7$ ($\bmod\,\gamma_8(F)$) | $(1, 1, 0)$ | $(2, 3)$ | $(0, 1)$ | Exact mod-$5$ pairs on `v`: $((y D [D, y]^3)^2, (y D^4)^{-2})$ for $W_1$; $((y D^2 [D, y])^2, (y D^3)^{-2})$ for $W_2$ (lifted to $m_{\mathbb{Z}} = 3$) |
| $n = 8$ ($\bmod\,\gamma_9(F)$) | $(1, 1, 0)$ | $(\le 4, \le 5)$ | $(0, 1)$ | **$W_1^{-2} W_2 \equiv r_1^5 \pmod{\gamma_9(F)}$ is a single integral fifth power** |
| $n = 9$ ($\bmod\,\gamma_{10}(F)$) | $(1, 1, 1)$ | $(\le 4, \le 5)$ | $(\le 4, \le 5)$ | Line `v` seeds $(1, -2, 2, -1)$ ($W_1$) and $(2, 1, -1, -2)$ ($W_2$) on $y D^{1..4}$ + deg-$3..5$ commutator corrections in `solve_v_integral` |
| $n = 10$ ($\bmod\,\gamma_{11}(F)$) | $(5, 5, 4)$ | — (jumps to $\ge 5$ lines) | — (jumps to $\ge 4$ lines) | Sharp phase transition: single-line `v` witnesses break at degree $10$ |
| $n = 11$ ($\bmod\,\gamma_{12}(F)$) | $(5, 5, 5)$ | $m_{\mathbb{F}_5} \ge 13$ (Part 2) | $m_{\mathbb{F}_5} \ge 12$ (`8` `E5B` left) | Nonexceptional $a + 2b \not\equiv 0$ already requires $\ge 13$ roots at degree $11$ |
| $n = 12$ ($\bmod\,\gamma_{13}(F)$) | — (not scanned) | $m_{\mathbb{F}_5} \ge 13$ (Part 2) | **$m_{\mathbb{F}_5} \ge 13$** (Part 3) | Exceptional `E5B` drops `320 -> 8 -> 0`, completing $m \ge 13$ for all $(a, b) \not\equiv (0, 0)$ |

### 2.2 Theorem: Every fifth-power product for $W_1^a W_2^b Z$ requires at least $13$ roots ($m \ge 13$)

Fix any $(a, b) \not\equiv (0, 0) \pmod 5$ and **any** $Z \in \gamma_5(P)$ ($P = \langle p, y \rangle$). Suppose $W_1^a W_2^b Z = \prod_{i=1}^m w_i^5$ in $F(x, y)$ (or merely in the mod-5 Magnus quotient $\mathbb{F}_5\langle\langle X, Y \rangle\rangle / I^{13}$). By `S30`, the nonzero abelianized root directions occupy at least $5$ of the $6$ projective lines $\{0, 1, 2, 3, 4, v\}$, with multiplicity $n_k \ge 2$ and zero weight sum on each occupied line. Writing $12 = n_z + \sum_k n_k$, up to slope translation $x \mapsto x y^c$ (conjugated back by $y^{-c}$ to preserve $P$) every $12$-root partition falls into one of the cases below, and **every single case has zero survivors**:

1. **Nonexceptional combinations ($a + 2b \not\equiv 0 \pmod 5$, scaled to $U + t E \bmod H$, $t \in \mathbb{F}_5$; all excluded at degree $11$):**
   - **`N0` (`6 pairs` on `01234v`, $n_z = 0$):** At degree $6$, $U \equiv \sum_{k=0}^4 A_k \equiv 4 A_v$, so the six line first moments are $(1 + \lambda, \dots, 1 + \lambda, \lambda) \bmod 5$ for $\lambda \in \mathbb{F}_5$. Filtering the $10^5$ or $10^6$ split-pair assignments modulo `H + all_diff_line[0..5]` and then restricting each split line to its two chosen quadratic prefixes `(k, i), (k, j)` leaves **`0` survivors** for all $\lambda, t \in \mathbb{F}_5$.
   - **`N1` (`01234`, avoiding `v`):** By `S32` (re-asserted in [`code/PairWidthTwelve.cpp`](../code/PairWidthTwelve.cpp) at rank `368`), leaving one finite slope and all zero-vector roots completely unrestricted while pairing the other four slopes already yields $10^4 \to 10 \to 0$. Thus at least **two** finite slopes must carry $\ge 3$ roots, forcing $n_z = 0$ and **`2 triples + 3 pairs`**. Up to slope translation and $k \mapsto -k$, the two triple lines are $(t_0, t_1) \in \{(0, 1), (0, 2)\}$. Filtering the $10^3$ split pairs on the 3 paired lines with $t_0, t_1$ completely free and then testing all $60 \times 60$ moment-$1$ 3-root prefixes on $(t_0, t_1)$ leaves **`0` actual 3-root survivors**.
   - **`N2` (`0123v`, omitting finite slope `4`):** Since $\operatorname{rk}(H + 0123v) = 380$ contains $E$ and misses $U$ (`380 -> 381`), **$n_z \ge 1$ is mandatory**, leaving `5 pairs + 2z` and `1 triple + 4 pairs + 1z`. `5 pairs + 2z` is already excluded by `S32`'s `verticalPair` (re-asserted at rank `364`, allowing *all* `z_cols`). For `1 triple + 4 pairs + 1z`, both `N2a` (`60` moment-$4$ triples on `v` + $4$ free-matched finite pairs + full `z_cols`) and `N2b` (`45` moment-$0$ triples on $k_t \in \{0, 1, 2, 3\}$ $\times$ `10` moment-$4$ pairs on `v` + $3$ free-matched finite pairs + full `z_cols`) leave **`0` survivors**.

2. **Exceptional combination ($a + 2b \equiv 0 \pmod 5$, scaled to $E = V - 2U \bmod H$; excluded through degree $12$):**
   Conjugation by $y^c$ shifts finite-line $\alpha_k \mapsto \alpha_k + c$ while preserving $E \bmod H$ (verified directly at degrees $11$ and $12$), normalizing the first finite paired line's quadratic coordinate to $0$.
   - **`E1` (`5 pairs + 2z` on `01234` and `0123v`):** Since $E \in \operatorname{span}(H + \text{5 lines})$ and $\ell(D) \notin \operatorname{span}(H + \text{5 lines})$, the two $z$-roots have opposite degree-2 scalars and contribute only inside `z_pair_diff = make_cols(D, 2, 0, 0)`. At degree $7$ ($z^5 = 0$), the 9-column cubic independence test pins `match = 2` on `0..3` and `match = 1` on `v` for `0123v`. Exhaustive check of all $625$ matched-$\alpha$ tuples at degree $12$ gives **`0` survivors** on both `01234` and `0123v`.
   - **`E2` (`1 triple + 4 pairs + 1z` on `01234` and `0123v`):** As re-verified directly, a single $z$-root must have vanishing degree-$2$ coefficient (otherwise its column is a nonzero multiple of $\ell(D)$ outside $H + \text{5 lines}$), making $z^5 \equiv 1 \pmod{(5, I^{15})}$ and reducing `E2` identically to the $11$-root `1 triple + 4 pairs` case of `S32`.
   - **`E3` (`2 triples + 3 pairs` on `01234` and `0123v`):** [`code/PairWidthTwelve.cpp`](../code/PairWidthTwelve.cpp) proves that **every** pair $(B_{t_1}, B_{t_2})$ of degree-$7$ second-moment columns ($\binom{5}{2} = 10$ pairs on each support) is **jointly linearly independent** modulo $H + \mathbb{F}_5 E + \text{all } 10\text{ cubics}$ at degree $7$. Thus both triples have vanishing 0th, 1st, and 2nd binomial moments; by $3 \times 3$ Vandermonde invertibility on $\le 3$ distinct residues, all three roots on each triple share a single $\alpha_{t_r}$. On `01234`, `625 -> 0` already at degree $11$. On `0123v`, at least one of the four finite lines $\{0, 1, 2, 3\}$ is a pair (hence has matched cubics `match = 2` by degree-$7$ independence); testing **all $4$** finite pair choices against all $7$ degree-$11$ surviving tuples at degree $12$ leaves **`0 / 28` survivors**.
   - **`E4` (`1 quadruple + 4 pairs` on `01234` and `0123v`):** On the quadruple line $k^*$, vanishing of the 0th, 1st, and 2nd binomial moments in $\mathbb{F}_5$ forces either:
     - $\le 3$ distinct $\alpha$-residues, where $3 \times 3$ Vandermonde invertibility forces every residue group to have weight sum $0 \bmod 5$, excluding any singleton (`3 + 1` or `2 + 1 + 1`) and leaving only **`4A`** (all four equal, already covered by `E3`) or **`4B`** (`2 + 2` split into two matched-$\alpha$ pairs on $k^*$ with distinct $\alpha \ne \alpha'$); or
     - **`4C`** (`4` distinct residues $\mathbb{F}_5 \setminus \{a_{\mathrm{miss}}\}$, whose 1-dimensional Vandermonde kernel is spanned by weights $s \cdot (1, 2, 3, 4)$ on $(a_{\mathrm{miss}} + 1, \dots, a_{\mathrm{miss}} + 4)$).
     Case `4C` has **`0` survivors** already at degree $11$ on both `01234` and `0123v`, and `4B` on `01234` has **`0` survivors** at degree $11$.
     On `0123v`, `4B` consists of $6$ matched-$\alpha$ pairs across $5$ lines ($5 \times 125 \times 10 = 6{,}250$ configurations). Because $w_j^5 - 1$ depends only on $(g_{k_j}, \alpha_j)$ through degree $6$, every BCH commutator correction $\frac{1}{2}[L(w_i^5), L(w_j^5)] = \frac{1}{2}(\ell(w_i^{w_j^5}) - \ell(w_i))$ agrees through degree $10$ with its $\beta = \gamma = 0$ value and lies inside the quintic-and-higher fixed-prefix span `m6_11[k][a] = make_cols(at_g(k, a), 1, 1, 6)`. Moreover, for any pair $p$ with matched cubic coordinates $\Delta\beta^{(p)} = (0, 0)$ (shared prefix $(\beta_{p,1}, \beta_{p,2}) \in \mathbb{F}_5^2$), `[D, y, x] == [D, x, y] mod m6_11` leaves $3$ quartic difference parameters $\Delta\gamma^{(p)} \in \mathbb{F}_5^3$ (`letters[3], [4], [6]`). In $w^5$, the leading factor starts at degree $5$, leaving degree budget $10 - 5 = 5$ above the linear term through degree $10$: a quartic factor adds degree $4 - 1 = 3$ and a cubic factor adds degree $3 - 1 = 2$, so any degree-$\le 10$ term involving a quartic factor has remaining budget $5 - 3 = 2$ — admitting at most one cubic factor and no second quartic factor. Consequently, $\Delta\gamma^{(p)}$ enters degree $9$ linearly and enters degree $10$ modulo `m6_11` strictly via the **rank-1 bilinear tensor** (also certified directly by assertion in `PairWidthTwelve.cpp` across all $25$ cubic pairs $(\beta_1, \beta_2) \in \mathbb{F}_5^2$, all $3$ quartic basis slots `QIDX[0..2]`, and the multi-quartic combination `(2, 3, 4)` for every $(k, a)$):
     $$
     s_p\big(\ell(w_p^+) - \ell(w_p^-)\big) \equiv \sum_{r=0}^2 \Delta\gamma_{p,r}\Big(q^{\mathrm{lin}}_{k_p,\alpha_p,r} + \beta_{p,1}\, q^{\mathrm{bil}}_{k_p,\alpha_p,r,0} + \beta_{p,2}\, q^{\mathrm{bil}}_{k_p,\alpha_p,r,1}\Big) \pmod{m6\_11[k_p][\alpha_p]^{(10)}}.
     $$
     Solving the degree-$8$ linear system for $\Delta\beta \in \mathbb{F}_5^{12}$ first:
     - When $\Delta\beta = 0$ (`378` `Q11` hits), solving the degree-$9$ linear system for $\Delta\gamma \in \mathbb{F}_5^{18}$ (`378` feasible configurations, each of free dimension $1$, i.e., $5$ solutions) and testing the resulting $12$-variable degree-$10$ linear system in $(\beta_{p,1}, \beta_{p,2})_{p=0}^5$ eliminates **all `378 -> 378 -> 0`**!
     - When $\Delta\beta \ne 0$ (`1,736` meet-in-the-middle `Q11` hits), pinning the active pairs to their exact cubic prefixes `(b1, b2), (b1', b2')` and applying the same degree-$9$/$10$ quartic-bilinear test to the remaining $\Delta\beta^{(p)} = (0, 0)$ pairs eliminates **all `1,736 -> 0`**!
   - **`E5` (`6 pairs` on `01234v`, $n_z = 0$):**
     - `E5A` ($\lambda \ne 0$, scaled to $\lambda = 1$ against $c E$, $c \in \{1..4\}$): **`0` Stage-1 hits** out of $4 \times 10^5$ $y^c$-orbit configurations ($10^6$ unreduced) already modulo `H + all_diff_line[0..5]` at degree $11$.
     - `E5B` ($\lambda = 0$, $3{,}125$ matched-$\alpha$ tuples with $\alpha_0 = 0$): degree-$8$ linear solve yields `320` $\Delta\beta \in \mathbb{F}_5^{12}$ solutions $\to 8$ degree-$11$ meet-in-the-middle cubic-pair hits $\to \mathbf{0}$ survivors at degree $12$.

| Partition of $12 = n_z + \sum_k n_k$ | Line support | Nonexceptional ($a + 2b \not\equiv 0$) | Exceptional ($E = V - 2U$, $a + 2b \equiv 0$) | Eliminating stage |
|---|---|---|---|---|
| `6 pairs` ($n_z = 0$) | `01234v` | `0` (`N0`, all $\lambda \in \mathbb{F}_5$) | `4e5 -> 0` (`E5A`); `320 -> 8 -> 0` (`E5B`) | Deg $11$ (`N0`, `E5A`), Deg $12$ (`E5B`) |
| `5 pairs + 2z` ($n_z = 2$) | `01234` / `0123v` | `0` (`S32` 1-free-line / `verticalPair`) | `625 -> 0` (`E1`, `z_pair_diff`) | Deg $11$ (`nonexc`), Deg $12$ (`E1`) |
| `1 triple + 4 pairs + 1z` ($n_z = 1$) | `01234` / `0123v` | `0` (`S32` / `N2a` & `N2b`) | `0` (`E2`, single-$z \implies z^5 = 1 \implies S32$) | Deg $11$ (`nonexc`), Deg $12$ (`E2`) |
| `2 triples + 3 pairs` ($n_z = 0$) | `01234` / `0123v` | `0` (`N1`, $60 \times 60$ triples) | `0 / 28` (`E3`, joint $(B_{t_1}, B_{t_2})$ + deg $12$) | Deg $11$ (`N1`), Deg $12$ (`E3`) |
| `1 quadruple + 4 pairs` ($n_z = 0$) | `01234` / `0123v` | `0` (`S32` / misses $U$ on `0123v`) | `0` (`4A`, `4C`, `4B`: `378 -> 378 -> 0` & `1736 -> 0`) | Deg $10$/$11$ (rank-1 bilinear `4B`) |

---

## 3. Level-One $\mathbb{Z}$-Perfectness ($H_1(D_1'; \mathbb{Z}) = 0$), Simple-Group Obstructions, and Affirmative Closure of `B38` (`BS17`–`BS18`)

### 3.1 Arbitrary-precision `BigInt` Level-1 perfectness over $\mathbb{Z}$ and non-$\mathrm{PSL}_2$ simple-group classification (`BS17`)

**Status:** **`P, author only and C, author only`** ([`code/LevelOnePerfectness.cpp`](../code/LevelOnePerfectness.cpp)).

For each of the five cyclic-row presentations (`tw1_plus`, `tw1_minus`, `tw2_plus`, `tw2_minus`, `G_B38`), let $G_1 = \langle u, a_0 \mid u^5 = 1,\, (a_0 u^{-k})^5 = 1\ (k = 0..4),\, [x_0, w_0] = 1 \rangle$ be the **7-relator Level-1 group**, and let $D_1 = \langle a_0, a_1, a_2, a_3, a_4 \rangle \trianglelefteq G_1$ ($[G_1 : D_1] = 5$). Because $[x_0, w_0] \in D_1'$, $a_i^5 = 1$, and all four step-$s$ norms ($s = 1..4$) abelianize to $e_0 + e_1 + e_2 + e_3 + e_4$, the row abelianization is $D_1 / D_1' \cong \mathbb{F}_5^4$ (`625` cosets), giving $625 \times 5 - 624 = 2{,}501$ Reidemeister–Schreier generators for $D_1'$.

1. **Exact integer perfectness $H_1(D_1'; \mathbb{Z}) = D_1' / [D_1', D_1'] = 0$:** Tracing the `14` Level-1 row relators (`5` fifth powers $a_i^5$, `4` step norms of `a_0`, and the `5` cyclic shifts of $[x_0, w_0]$) across all `625` cosets in base-$10^9$ `BigInt` arithmetic (with `assert(q * b + rem == a)` on every Euclidean division), sparse Markowitz unit-pivot ($\pm 1$) elimination followed by total `(row, col)` minimum-$\lvert\cdot\rvert$ unimodular Euclidean reduction reduces **all `2,501 / 2,501` diagonal pivots to `1` over $\mathbb{Z}$** in every case:

   | Presentation | $(x_0, w_0)$ | Unit ($\pm 1$) pivots | Euclidean remainder cols | Final $\mathbb{Z}$-pivots $= 1$ | Peak intermediate $\lvert\text{BigInt}\rvert$ |
   |---|---|---:|---:|---:|---|
   | `tw1_plus` | $(a_0,\, a_1 a_0 a_2^{-1})$ | `2,496 / 2,501` | `5` | **`2,501 / 2,501`** | `847,261,536` |
   | `tw1_minus` | $(a_0,\, a_1 a_0^{-1} a_2^{-1})$ | `2,496 / 2,501` | `5` | **`2,501 / 2,501`** | `44,107,926` |
   | `tw2_plus` | $(a_0,\, a_1 a_0^2 a_2^{-1})$ | `2,476 / 2,501` | `25` | **`2,501 / 2,501`** | $\approx 4.89 \times 10^{28}$ |
   | `tw2_minus` | $(a_0,\, a_1 a_0^{-2} a_2^{-1})$ | `2,482 / 2,501` | `19` | **`2,501 / 2,501`** | $\approx 1.60 \times 10^{24}$ |
   | `G_B38` | $(a_1 a_0^{-1},\, a_0 a_1 a_3^{-1} a_0)$ | `2,465 / 2,501` | `36` | **`2,501 / 2,501`** | $\approx 8.24 \times 10^{58}$ (`59` digits; overflows `__int128`) |

   By `derived_perfect_commute_of_isSolvable` and `derived_perfect_finite_range_card_dvd` (§1.1), **every** solvable homomorphic image of the 7-relator group $G_1$ (even infinite or non-torsion!) kills $D_1'$, makes $[a_0, a_1] = 1$, and has finite cardinality dividing $5^5 = 3{,}125$.

2. **Non-$\mathrm{PSL}_2$ simple-group classification at Level 1:** Extending the universal $\mathrm{PSL}_2(K)$ theorem of `BS14` ([`code/TwistTwoObstructions.py`](../code/TwistTwoObstructions.py)), let `lv1_all` count choices of $a_0$ of order $5$ satisfying $(a_0 u^{-k})^5 = 1$ ($k = 1..4$) for a fixed order-$5$ element $u$, and let `lv1_noncomm` count those with noncommuting adjacent rows $[a_0, a_0^u] \ne 1$ ($a_0^u = u^{-1} a_0 u$):
   - **Single 5-cycles in $S_n$ for all $n \ge 1$:** Fix $u = (0, 1, 2, 3, 4)$. Any single 5-cycle $a_0 \in S_n$ whose support is disjoint from $\{0..4\}$ (moving $5$ external points when $n \ge 10$) commutes with $u$, so $(a_0 u^{-k})^5 = a_0^5 u^{-5k} = 1$ holds trivially and $a_0^u = a_0$, giving $[a_0, a_0^u] = 1$. Any single 5-cycle $a_0$ overlapping $\{0..4\}$ moves at most $4$ points outside $\{0..4\}$; conjugating by a permutation fixing $\{0..4\}$ pointwise maps its external support into $\{5, 6, 7, 8\} \subset S_9$. Across all $\binom{9}{5} \cdot 4! = 3{,}024$ single 5-cycles in $S_9$, only `4` ($\{u, u^2, u^3, u^4\}$) satisfy $(a_0 u^{-k})^5 = 1$ ($k = 1..4$), giving **`lv1_noncomm = 0`** across all single 5-cycles in $S_n$ for every $n \ge 1$.
   - **Double 5-cycles in $A_{10}, A_{11}, A_{12}$:** Up to $S_N$-conjugation, fix $u = (0,1,2,3,4)(5,6,7,8,9)$. Across all `72,576` ($A_{10}$), `798,336` ($A_{11}$), and `4,790,016` ($A_{12}$, `--full`) double 5-cycles $a_0 \in A_N$, **`lv1_all = 16`** ($\langle (0,1,2,3,4), (5,6,7,8,9) \rangle \setminus \text{axes}$) and **`lv1_noncomm = 0`** (both asserted directly).
   - **$\mathrm{PSL}_3(\mathbb{F}_5) \cong \mathrm{SL}_3(\mathbb{F}_5)$ (`15,624` order-5 matrices across both unipotent classes: `744` transvections + `14,880` regular unipotents) and $\mathrm{PSp}_4(\mathbb{F}_3)$ (`5,184` order-5 projective elements in a single $\mathrm{Sp}_4(\mathbb{F}_3)$-conjugacy class, since $\Phi_5$ is irreducible over $\mathbb{F}_3$ and $|C_{\mathrm{Sp}_4(\mathbb{F}_3)}(U)| = 3^2 + 1 = 10$):** per fixed class representative $u$, `lv1_all = 1,124` (`U_trans`), `124` (`U_reg`), and `4` ($\mathrm{PSp}_4(\mathbb{F}_3)$), with **`lv1_noncomm = 0`** in every case.
   - **$\mathrm{PSL}_3(\mathbb{F}_4)$ (`20,160` elements, `8,064` order-5 projective elements):** Unlike every group above, for a **fixed** order-$5$ element $u \in \mathrm{PSL}_3(\mathbb{F}_4)$ the 6 fifth-power laws $u^5 = (a_0 u^{-k})^5 = 1$ ($k = 0..4$) admit **`600` noncommuting choices of $a_0$** (`lv1_all = 604`, `lv1_noncomm = 600` per fixed $u$). Because $|Z(\mathrm{SL}_3(\mathbb{F}_4))| = 3$ is coprime to $5$, every order-$5$ element of $\mathrm{PSL}_3(\mathbb{F}_4)$ has a unique order-$5$ lift in $\mathrm{SL}_3(\mathbb{F}_4)$, whose two nontrivial eigenvalue-trace classes ($\operatorname{Tr} \in \mathbb{F}_4 \setminus \{0, 1\}$) are swapped by the $\mathbb{F}_4$-Frobenius automorphism; $\mathrm{GL}_3(\mathbb{F}_4)$-conjugation together with Frobenius preserves all fifth-power and commutator tests and acts transitively on all $8{,}064$ order-$5$ elements of $\mathrm{PSL}_3(\mathbb{F}_4)$, yielding **$8{,}064 \times 600 = 4{,}838{,}400$ ordered noncommuting Level-$1$ pairs $(u, a_0)$**. Flat-bitmap BFS proves that **all `600 / 600` per fixed $u$ (hence all $4{,}838{,}400$ ordered pairs) generate the entire simple group $\mathrm{PSL}_3(\mathbb{F}_4)$** (`full_20160_epimorphisms = 600`), **`0 / 600` lift to fifth-power solutions in the triple cover $\mathrm{SL}_3(\mathbb{F}_4)$** (`sl3_lifts = 0`), and **the single commutator $[x_0, w_0] = 1$ kills all `600 / 600` across all five presentations** (`hits = (0, 0, 0, 0, 0)`).

### 3.2 Affirmative resolution of `Burnside-5` Open Problem 10 (`G_B38` closure at $L = 3$) and `30,000,000`-coset doubling-twist table (`BS18`)

**Status:** **`P, author only and C, author only`** ([`code/TwistCosetProbe.cpp`](../code/TwistCosetProbe.cpp), [`lean/DerivedPerfectAndPalindromes.lean`](../lean/DerivedPerfectAndPalindromes.lean)).

Let $G$ be any group of exponent dividing $5$ and let $q, v \in G$ satisfy `FirstCoordinate.Test q v`, i.e.,
$$
[q_1 q_0^{-1},\, q_0 q_1 q_3^{-1} q_0] = 1, \qquad q_i := \operatorname{cj}(q, v^i) = v^{-i} q v^i.
$$
Put $D = \operatorname{Normalizer.N}(v, q) = \langle q_0, q_1, q_2, q_3, q_4 \rangle$ and $H = \operatorname{b38Sub}(q, v) = \langle q_1 q_0^{-1},\, q_0 q_1 q_3^{-1} q_0 \rangle \le D$. Every relator built by `build_row_relators("bA", "abDa", 3)` in [`code/TwistCosetProbe.cpp`](../code/TwistCosetProbe.cpp) (`282` canonical cyclic relators of lengths `5:9, 10:48, 15:225`) holds identically in $D$:
- the commutator relators are $\operatorname{cj}([q_1 q_0^{-1}, q_0 q_1 q_3^{-1} q_0], v^s) = 1$ ($s \in \{0..4\}$); and
- for every row word $r(q_0, \dots, q_4) \in D$ of length $\le 3$, base shift $b_0 \in \{0..4\}$, and step $s \in \{0..4\}$, putting $w = \operatorname{cj}(r, v^{b_0}) \in D$ gives
  $$
  \prod_{j=0}^4 \operatorname{shift\_word}(r, b_0 + j s)
  = \prod_{j=0}^4 \operatorname{cj}(w, v^{j s})
  = \big(w \cdot (v^s)^{-1}\big)^5 \cdot (v^s)^5
  = 1 \cdot 1 = 1 \quad\text{in } G.
  $$

Running pure breadth-first Felsch coset enumeration (`./TwistCosetProbe --b38`, i.e., `--cap 12000000 --len 3 --only G_B38`) defines `11,705,963` cosets and triggers `11,705,938` coincidences (`137.9s`), **closing completely to `25` live cosets** (`[D : H] \le 25` — the index upper bound follows by induction on word length from the valid Felsch relator deductions during the enumeration, while the post-closure checks below verify completeness and the resulting $25$-point action):
1. all `10` generator columns are bijections on the `25` live cosets;
2. all `282` relators fix every live coset, and both generators of $H$ fix coset `rep(1)`; and
3. every commutator $[q_i, q_j]$ ($0 \le i < j < 5$) fixes every live coset ($[D, D] \le \operatorname{core}_D(H) \le H$).

Combining `[D : H] \le 25` (hence `(b38Sub q v).IsFiniteRelIndex (Normalizer.N v q)`) with `b38_commute_and_finite_of_relIndex` and `b38_equation_finite_of_relIndex` (§1.3) proves unconditionally:
- **$[q_0, q_1] = 1$ (`Commute q (cj q v)`) and $\operatorname{Finite}\langle q, v \rangle$ in every group $G$ of exponent dividing five satisfying $[q_1 q_0^{-1}, q_0 q_1 q_3^{-1} q_0] = 1$**, proving [`../burnside-5/STATUS.md`](../../burnside-5/STATUS.md) **Open Problem 10** in the affirmative;
- $\lvert\langle q, v \rangle\rvert \le 5^5$, and the universal `B38` group $G_{B38}$ has **exact order $5^5 = 3{,}125$**: since $\langle q, v \rangle$ is a finite $5$-group, $D \le \langle q, v \rangle$ is nilpotent; modulo $\gamma_3(D)$, $[q_i, q_{i+1}] = 1$ and $\sum_{j=0}^4 [q_0, q_j] \equiv 0$ reduce $[q_1 q_0^{-1}, q_0 q_1 q_3^{-1} q_0] = 1$ to $[q_0, q_2]^{-2} \equiv 1 \pmod{\gamma_3(D)}$, forcing $\gamma_2(D) = \gamma_3(D)$ and hence $D' = \{1\}$, $\lvert D \rvert \le 5^4$, and $\lvert\langle q, v \rangle\rvert \le 5^5$ (matching the order-$5^5$ finite quotient of `B39`); and
- in every group of exponent dividing five, `FirstCoordinate.Equation x y` alone forces `Finite ⟨x, y⟩` (of order dividing $5^5$) and suffices for the fourth-step return in `B35` (leaving establishment of `FirstCoordinate.Equation` at the `B35` Engel pair — Open Problem 9 — open).

By contrast, `tw2_plus` and `tw2_minus` remain **open** across both pure Felsch and Sims `HLT+Felsch` (note that `HLT+Felsch` also leaves `G_B38` open at `30,000,000` cosets because HLT chain definitions spend the coset cap before reaching the breadth-first collapse radius):

| Group | Mode | Norm length $L$ | Canonical relators | Coset cap | Outcome | Live cosets | Defined | Coincidences |
|---|---|---:|---:|---:|---|---:|---:|---:|
| `tw1_plus` | `Felsch` | $2$ | `57` | `500,000` | **`CLOSED`** | **`25`** | `22,184` | `22,159` |
| `tw1_minus` | `Felsch` | $2$ | `57` | `500,000` | **`CLOSED`** | **`25`** | `61,178` | `61,153` |
| **`G_B38`** | **`Felsch`** | **$3$** | **`282`** | **`12,000,000`** | **`CLOSED`** | **`25`** | **`11,705,963`** | **`11,705,938`** |
| `tw2_plus` | `Felsch` | $3$ | `282` | `30,000,000` | `OPEN` | `29,999,954` | `30,000,000` | `46` |
| `tw2_minus` | `Felsch` | $3$ | `282` | `30,000,000` | `OPEN` | `29,999,985` | `30,000,000` | `15` |
| `tw2_plus` | `HLT+Felsch` | $2$ | `57` | `30,000,000` | `OPEN` | `29,979,801` | `30,000,000` | `20,199` |
| `tw2_minus` | `HLT+Felsch` | $2$ | `57` | `30,000,000` | `OPEN` | `29,976,221` | `30,000,000` | `23,779` |
| `G_B38` | `HLT+Felsch` | $2$ | `57` | `30,000,000` | `OPEN` | `29,976,490` | `30,000,000` | `23,510` |
| `tw2_plus` | `HLT+Felsch` | $3$ | `282` | `30,000,000` | `OPEN` | `29,726,049` | `30,000,000` | `273,951` |
| `tw2_minus` | `HLT+Felsch` | $3$ | `282` | `30,000,000` | `OPEN` | `29,738,452` | `30,000,000` | `261,548` |
| `G_B38` | `HLT+Felsch` | $3$ | `282` | `30,000,000` | `OPEN` | `29,678,616` | `30,000,000` | `321,384` |
| `tw2_plus` | `HLT+Felsch` | $4$ | `1,783` | `5,000,000` | `OPEN` | `4,891,246` | `5,000,000` | `108,754` |
| `tw2_minus` | `HLT+Felsch` | $4$ | `1,783` | `5,000,000` | `OPEN` | `4,891,713` | `5,000,000` | `108,287` |
| `G_B38` | `HLT+Felsch` | $4$ | `1,783` | `5,000,000` | `OPEN` | `4,890,529` | `5,000,000` | `109,471` |

---

## 4. Exact Replay Commands

From `research/burnside-schreier` (ensure `scripts/packages.sh research/burnside-5` has been run first; the `lake build --wfail` line below builds every direct `Burnside5` and `Mathlib` import of `DerivedPerfectAndPalindromes.lean` on a fresh checkout; keep assertions enabled — do not pass `-DNDEBUG`):

```sh
(cd ../burnside-5 && lake build --wfail Burnside5.Core.CenteredProduct Burnside5.Core.FirstResidual Burnside5.Core.Single Burnside5.Core.Short Mathlib.GroupTheory.Solvable)
(cd ../burnside-5 && lake env lean -j1 -s 131072 -DwarningAsError=true ../burnside-schreier/lean/DerivedPerfectAndPalindromes.lean)

SCRATCH_BIN="$(mktemp -d)"
c++ -O3 -std=c++17 -Wall -Wextra -Werror code/PairWidthTwelve.cpp -o "$SCRATCH_BIN/PairWidthTwelve"
"$SCRATCH_BIN/PairWidthTwelve"

c++ -O3 -std=c++17 -Wall -Wextra -Werror code/LevelOnePerfectness.cpp -o "$SCRATCH_BIN/LevelOnePerfectness"
"$SCRATCH_BIN/LevelOnePerfectness"          # default (~33s, includes A_10 and A_11)
# "$SCRATCH_BIN/LevelOnePerfectness" --full # optional (~52s, adds 4,790,016 double 5-cycles in A_12)

c++ -O3 -std=c++17 -Wall -Wextra -Werror code/TwistCosetProbe.cpp -o "$SCRATCH_BIN/TwistCosetProbe"
"$SCRATCH_BIN/TwistCosetProbe"              # default fast check (~1.5s, cap = 500,000, L = 2)
"$SCRATCH_BIN/TwistCosetProbe" --b38        # replay G_B38 L = 3 closure (~138s, cap = 12,000,000, ~480 MB RAM)
rm -rf "$SCRATCH_BIN"
```
