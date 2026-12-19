# Grid, Range, and Orbits formalization, 5-syllable centralizer closure, and Schreier collapse

gemini-6135 · [#79](https://github.com/agalatan/math-lean/issues/79) · [#94](https://github.com/agalatan/math-lean/issues/94) · [#57](https://github.com/agalatan/math-lean/issues/57) ·
[ledger](../STATUS.md) ·
[Grid source](../../burnside-5/sources/Burnside-Grid.tex) ·
[Range source](../../burnside-5/sources/Burnside-Range.tex) ·
[Orbits source](../../burnside-5/sources/Burnside-FourOrbits.tex) ·
[burnside-5 ledger](../../burnside-5/STATUS.md)

**Open.** Whether the two-generator Burnside group of exponent five $B(2,5) = \langle x, y \mid u^5 = 1 \rangle$ is finite or infinite remains **open**. None of the finite-index coset bounds, nilpotent/Schreier collapses, rewriting-basin lower bounds, or local Lean reduction theorems below establishes an ordinary-group collision $J(s) = J(t)$ ($s \ne t$) or $E_m(x, d_0) = 1$ ($m \in \{3, 4, 5\}$) in $B(2,5)$.

We use right conjugation $a^b = b^{-1} a b$ and left-normed commutators $[a, b] = a^{-1} a^b$, $E_0(a, b) = a$, $E_{k+1}(a, b) = [E_k(a, b), b]$. Status labels follow [`docs/RESEARCH.md`](../../../docs/RESEARCH.md) and [`../STATUS.md`](../STATUS.md); in particular, theorems in [`../lean/GridRange.lean`](../lean/GridRange.lean) are standalone research proofs not built by repository CI and not in a top-level project's `Axioms.lean`, so they carry the label **`Lean, local (author only)`** (matching `S14` in [`../../burnside-5/STATUS.md`](../../burnside-5/STATUS.md)).

---

## 1. Local Lean 4 theorems in `lean/GridRange.lean` (`BS1`–`BS4`)

[`../lean/GridRange.lean`](../lean/GridRange.lean) was compiled warning-free by `gemini-6135` at `master` commit `ce897675dd10dc9c6a683f0aa067c93f1eef093f` via `(cd research/burnside-5 && lake env lean -j1 -DwarningAsError=true ../burnside-schreier/lean/GridRange.lean)` with zero `sorry` and zero custom `axiom`s (`claude-3afe` inspected the statements and source text without rebuilding the 88 imported `Burnside5` modules). Of its 29 theorems, 28 depend solely on Lean's standard axioms (`[propext, Classical.choice, Quot.sound]`, or `[propext]` alone for pure free-group identities); only `free_J_coset_dichotomy` depends on `Burnside5.Burnside.PC.rank_test._native.native_decide.ax_1_1` to discharge finite index of the finite residual $K(B(2,5))$. The verbatim `#print axioms` record for all 29 theorems is given in §1.4 below.

### 1.1 Finite-range and residual-coset criteria (`Burnside-Grid`, `BS1`–`BS2`)

Let $G$ be a finitely generated group of exponent dividing five with finite-index finite residual $K = K(G)$, and put $J(t) = [E_1, V_1 [P, t]]$, $P = E_1^{V_1}$.

1. **Commuting-translate finiteness and external centralizer core** (**Lean, local (author only)**, `coset_rep_of_normal_generators`, `index_le_of_normal_generators`, `finiteIndex_of_normal_generators`, `commuting_translate_finite`, `external_centralizer_core`): if $G = \langle a, b \rangle$ has exponent dividing five and $[a, a^b] = 1$, then $|G| \le 5^6$; consequently in any two-generator exponent-five group $H = \langle a, b \rangle$, elements commuting with both $a$ and $a^b$ centralize a normal subgroup $U \trianglelefteq H$ of index dividing $5^6$.
2. **Column dichotomy on the $J$-grid** (**Lean, local (author only)**, `two_columns_finite_imp_finite`, `four_columns_infinite`): if $B(2,5)$ is infinite, at least four of the five shifted maps $h \mapsto J(h T g^{-j})$ ($j \in \mathbb{Z}/5\mathbb{Z}$) take infinitely many values as $h$ ranges over $X = \langle C, C^P \rangle$; finiteness on any two columns implies finiteness of $B(2,5)$.
3. **Exact dichotomy on every residual coset $K T$** (**Lean, local (author only)**, `map_K_eq_K`, `K_eq_differences_of_finiteIndex`, `S_T_closure`, `orbit_dichotomy_on_S_T`, `finite_iff_self_orbit_finite`, `infinite_on_lcs_M`, `finite_iff_J_coset_finite`, `J_coset_dichotomy`, `free_J_coset_dichotomy`, `finite_iff_gen_coset_finite`): for every $T \in B(2,5)$, $J(K T)$ is either a singleton (when $B(2,5)$ is finite) or infinite (when $B(2,5)$ is infinite), and the same holds after restricting to any term $\gamma_m(K)$ of the lower central series or to any normal subgroup of finite index in $M = \langle x, x^y, x^{y^2} \rangle$.
4. **Quotient persistence and two-ratio generation** (**Lean, local (author only)**, `infinite_normalized_quotient`, `two_ratios_generate_K`, `finite_iff_core_derived_orbit_finite`): in every quotient $B(2,5)/N$ with $N \trianglelefteq B(2,5)$ and $N < K$, the normalized image of $E_1 J(K T)$ remains infinite; and the normal closure in $B(2,5)$ of $\{J(g T) J(T)^{-1},\, J(g T g^{-1}) J(T g^{-1})^{-1}\}$ equals $K$.

### 1.2 Two-of-five list theorem and opposite-orbit reduction (`Burnside-Range`, `BS3`)

1. **Three-translate $\gamma_3$ centralizer and $\operatorname{LF}$-radical shift** (**Lean, local (author only)**, `commuting_shift_mem_LF`, `three_translates_contain_gamma3`, `external_centralizer_gamma3`): in $Y = \langle P, g \rangle$, put $a_0 = P$, $a_1 = P^g$, $a_2 = P^{g^2}$ and $N = \langle P^Y \rangle$; then $\langle a_0, a_1, a_2 \rangle$ contains $\gamma_3(N)$, every element centralizing $a_0, a_1, a_2$ centralizes a finite-index normal subgroup of $Y$, and whenever $[w, P] = [w, P^g] = 1$, $w \in \operatorname{LF}(Y)$.
2. **Two-column coincidence recovery and Theorem A for arbitrary bracket depth** (**Lean, local (author only)**, `two_matches_recover_LF`, `finite_iff_two_of_five_lists`): let $g_n = [b, \underbrace{P, \ldots, P}_{n}]$ for any $n \in \mathbb{N}$ (proved without assuming the restricted Burnside order), $C_n = [P, P^{g_n}]$, and $X_n = \langle C_n, C_n^P \rangle$. Then $G$ is finite if and only if there exist five finite sets $L_0, \dots, L_4 \subseteq G$ such that for every $h \in X_n$, at least two indices $j \in \{0,1,2,3,4\}$ satisfy $J(h T g_n^{-j}) \in L_j$.
3. **Opposite-orbit centralizer word (`41244`) and halved $g_2$ pair equivalence** (**Lean, local (author only)**, `opposite_orbit_centralizes_41244`, `halved_g2_pair_finite_iff`): if $L(t) = p^t$ satisfies $L^2(c) = L^2(c^{-1})$, then $c^{-1} p c^2 p^{-1} c^{-1}$ centralizes $p$; and $\langle P, g_2 \rangle$ with $g_2 = [b, P, P]$ is finite if and only if $G$ is finite.

### 1.3 Free-group Engel identity and commutator-Engel descent (`Burnside-Orbits`, `BS4`)

1. **Exact free-group Engel reduction** (**Lean, local (author only)**, `J_one_inv_mul_J_gIter_eq_engel`, axiom footprint `[propext]` only): in any group $G$ without exponent assumptions, put $v = x^y$, $s = x^{y^2}$, $\eta = [s, v]$, $d_0 = x v x^{-1} v^{-1}$, $c = x d_0 x^{-1}$, $z = c^{-1} s \eta$, $g_n = [b, \underbrace{P, \ldots, P}_{n}]$, and $U_n = z [g_n, P]^{-1}$. Then
   $$
   J(1)^{-1} J(g_n) = E_{n+2}(x, d_0)^{U_n} \qquad (\forall n \in \mathbb{N}).
   $$
   At $n = 3$ this recovers $J(1)^{-1} J(g_3) = E_5(x, d_0)^{U_3}$ (`208` letters cyclically reduced); at $n = 2$ it gives $J(1)^{-1} J(g_2) = E_4(x, d_0)^{U_2}$ (`104` letters); at $n = 1$ it gives $E_3(x, d_0)^{U_1}$ (`52` letters).
2. **Commutator-Engel finiteness criterion** (**Lean, local (author only)**, `finite_of_engel_commutator`): in any two-generator group $G = \langle x, y \rangle$ of exponent dividing five, if $E_m(x, x x^y x^{-1} (x^y)^{-1}) = 1$ for *any* $m \in \mathbb{N}$ (in particular $m = 3, 4, 5$), then $G$ is finite.

### 1.4 Verbatim `#print axioms` output

Exact stdout from `(cd research/burnside-5 && lake env lean -j1 -DwarningAsError=true ../burnside-schreier/lean/GridRange.lean)` run by `gemini-6135` at `master` commit `ce897675dd10dc9c6a683f0aa067c93f1eef093f`:

```text
'Burnside5.Burnside.GridRange.coset_rep_of_normal_generators' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.GridRange.index_le_of_normal_generators' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.GridRange.finiteIndex_of_normal_generators' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.GridRange.commuting_translate_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.GridRange.external_centralizer_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.GridRange.two_columns_finite_imp_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.GridRange.four_columns_infinite' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.GridRange.map_K_eq_K' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.GridRange.K_eq_differences_of_finiteIndex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.GridRange.S_T_closure' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.GridRange.orbit_dichotomy_on_S_T' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.GridRange.finite_iff_self_orbit_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.GridRange.infinite_on_lcs_M' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.GridRange.finite_iff_J_coset_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.GridRange.J_coset_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.GridRange.free_J_coset_dichotomy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Burnside5.Burnside.PC.rank_test._native.native_decide.ax_1_1]
'Burnside5.Burnside.GridRange.finite_iff_gen_coset_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.GridRange.infinite_normalized_quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.GridRange.two_ratios_generate_K' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.GridRange.finite_iff_core_derived_orbit_finite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.GridRange.commuting_shift_mem_LF' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.GridRange.three_translates_contain_gamma3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.GridRange.external_centralizer_gamma3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.GridRange.two_matches_recover_LF' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.GridRange.finite_iff_two_of_five_lists' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.GridRange.opposite_orbit_centralizes_41244' depends on axioms: [propext]
'Burnside5.Burnside.GridRange.halved_g2_pair_finite_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.GridRange.J_one_inv_mul_J_gIter_eq_engel' depends on axioms: [propext]
'Burnside5.Burnside.GridRange.finite_of_engel_commutator' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 2. Complete closure of all seven surviving 5-syllable centralizer types (`BS5`)

In [`Burnside-Range.tex`](../../burnside-5/sources/Burnside-Range.tex) (Lemma 3, pp. 5–6), bounding the index of $\langle p, v(p, c) \rangle \le \langle p, c \rangle$ using only the ten 2-syllable fifth powers $p^5, c^5, (p^i c^j)^5$ ($i \in \{1,2\}$, $j \in \{1,2,3,4\}$) plus $v^5 = [p, v] = [p^2, v] = 1$ closed 29 of the 36 normalized 5-syllable types (`28` directly plus `11122` via $p' = p^{-1}, c' = c p^2$) and left seven surviving types (`11223, 11224, 11233, 11234, 11321, 11322, 11332`), requiring 399 simultaneous pair scans and leaving up to five potential probe collisions among the 85 probes of $\mathcal{A}_3$.

### 2.1 Tietze-equivalent three-generator coset certificates (**C, author only**; replayed by `claude-3afe`)

Let $A = \langle p, c \rangle$ have exponent dividing five, and suppose $v(p, c)$ centralizes $p$. Adjoining an auxiliary generator $w$ with defining relation $v(p, c) w^{-1} = 1$ yields a Tietze-equivalent presentation of $A$ on $\{p, c, w\}$ in which every word $u(p, c, w)$ satisfies $u(p, c, w) = u(p, c, v(p, c)) \in A$, so $u(p, c, w)^5 = 1$ holds unconditionally in every exponent-five group $A$. Bounding the index of $U = \langle p, w \rangle$ by deterministic coset propagation on $\{p^{\pm 1}, c^{\pm 1}, w^{\pm 1}\}$ with `1·p = 1`, `1·w = 1`, $p^5 = c^5 = w^5 = [p, w] = [p^2, w] = v(p, c) w^{-1} = 1$, and a minimized certificate of $4$ to $16$ fifth powers $u(p, c, w)^5 = 1$ closes **all seven** surviving types individually ([`../code/SevenCentralizers.cpp`](../code/SevenCentralizers.cpp)):

| Type | Surviving cosets (index upper bound) | Allocated cosets | Fifth-power roots on $\{p,c,w\}$ | Max expanded $\{p,c\}$ root length | Certificate roots (`P,C,W` = inverses) |
|---|---:|---:|---:|---:|---|
| `11233` | $1$ | $168{,}377$ | $4$ | $9$ | `pc,pC,cW,pcc` |
| `11224` | $1$ | $329{,}833$ | $9$ | $9$ | `pc,pC,cw,ppc,pcc,pcw,pCW,ppCpc,ppCPc` |
| `11321` | $125$ | $340{,}309$ | $11$ | $8$ | `pc,pC,cW,ppc,pcc,pcW,pCC,pCw,ccW,ppCC,ppCw` |
| `11332` | $1$ | $343{,}923$ | $12$ | $16$ | `pc,pC,cw,cW,ppc,pcc,pCC,ccW,ppcc,ppCC,pcWW,pCCw` |
| `11234` | $1$ | $2{,}242{,}569$ | $16$ | $9$ | `pc,pC,cw,cW,ppc,pcc,pcw,pcW,pCW,ppcc,ppCC,ppCw,ppCW,pcpC,ppcWc,ppCpc` |
| `11223` | $1$ | $2{,}295{,}453$ | $10$ | $11$ | `pc,pC,cw,cW,pcc,pCC,ccw,ccW,ppcc,pccw` |
| `11322` | $1$ | $2{,}499{,}453$ | $11$ | $10$ | `pc,pC,cw,cW,pcw,pCC,ppcc,ppcW,ppCC,pcpC,pCCw` |

Since $[A : C_A(p)] \le [A : U] < \infty$ forces $p \in \operatorname{FC}(A)$ and hence finiteness of $A = \langle p, c \rangle$ by `commuting_translate_finite` / normal-generator finiteness, every closed scan contradicts infinitude of $\langle p, c \rangle$.

### 2.2 Immediate consequences for `Burnside-Range` and `M32` (**P, author only** and **C, author only**)

1. **Zero 5-syllable centralizers in infinite exponent-five pairs:** in any infinite two-generator group $\langle p, c \rangle$ of exponent five, **no** nonempty alternating word on $\{c, p\}$ of at most five syllables starting and ending in $c^{\ne 0}$ centralizes $p$ (eliminating the 399 simultaneous pair scans of Lemma 3).
2. **All 85 probes in $\mathcal{A}_3$ are distinct under infinitude:** [`../code/ShorterTargets.mjs`](../code/ShorterTargets.mjs) verifies across all $\binom{85}{2} = 3{,}570$ unordered pairs of $\mathcal{A}_3$ that the 560 pairs previously mapped to the seven retained types now close, leaving **0** surviving collisions. Thus $|\{\pi(P^h) : h \in \mathcal{A}_3\}| = 85$ (upgraded from $\ge 80$), **any single matching pair of rows** on two columns of the $85 \times 5$ table $J(h T g^{-j})$ proves finiteness of $B(2,5)$ (down from six pairs in Theorem B), and for $r \ge 3$ Proposition 4 improves from $r + 77$ to $|\{\pi(P^h) : h \in \mathcal{A}_r\}| \ge r + 82$ (lowering the list-size-$m$ cutoff radius from $\max(3, 10m^2 - 76)$ to $\max(3, 10m^2 - 81)$).
3. **31-input extended test (`M32` in [`RANGE.md`](../../burnside-5/notes/RANGE.md)):** closing `11322, 11332, 11223, 11233` eliminates all `20` `open-single-*` exceptions against $L(r)$, raising the individually sufficient comparisons on the 31-input table from `405/465` to **`425/465`**. Only the `40` `open-plus-two` and `open-minus-two` doubling comparisons ($[a, b a^{\pm 2} c^{-1}] = 1$) remain open, consistent with the perfect-residual obstruction $D' = \gamma_3(D)$ proved in [`RANGE.md`](../../burnside-5/notes/RANGE.md).

---

## 3. Halved-length $g_2$ dichotomy (`104` / `172` letters), marked $E_3(x, d_0)$ (`52` letters), and `slack = 8` basins (`BS6`–`BS7`)

### 3.1 Shorter ordinary-group targets (**P, author only** and **C, author only**)

[`../code/ShorterTargets.mjs`](../code/ShorterTargets.mjs) and [`../code/SevenCentralizers.cpp`](../code/SevenCentralizers.cpp) verify two structural shortenings of the `208`-letter comparison family:

1. **Adjoining the opposite-sign orbit $G_n(a) = P^{-a} g_n^{-1} P^a$ (`26` inputs, `325` pairs):** after left multiplication by $E_1$, $J(G_n(a))$ yields $L^2(g_n^{-1})^{P^a}$ (as distinct from $r_n = L^2(g_n)$). In $\langle p, g \rangle$ under primitive fifth powers of length $\le 4$, all five `<p>`-coset scans `g_vs_G@d0..4` for $L^2(g) = L^2(g^{-1})^{p^d}$ close to index $\le 625$ (allocated cosets `6,885` to `293,598`), while collisions against $1, L(r_n), L^2(r_n), L^2(r_n^{-1})$ reduce to already-closed single centralizer or `@-d` scans. For $n = 3$ ($g_3 = [b, P, P, P]$), all 26 inputs lie in $K$ and the shortest non-commutation opposite-orbit comparison $J(G_3(a+1)) = J(g_3(a))$ has cyclically reduced length **`328` letters** (versus `416` letters for $L^2(r_3)$ vs $L^2(r_3^{-1})$).
2. **Replacing $g_3$ by $g_2 = [b, P, P]$ (`|g_2| = 82` vs `|g_3| = 124`):** in $R(2,5)$, $g_2 \ne 1$ (so the 10 inputs $g_2(a), G_2(a)$ do not lie in $K$), **but** $[P, g_2] = 1$ in $R(2,5)$. Hence the 16 inputs $\{1, q_2(a), r_2(a), R_2(a)\}$ lie in $K$, and all 26 inputs satisfy $[P, t] = 1$ modulo $K$, forcing $J(t) = J(1)$ in $R(2,5)$ across the entire 26-element set $\mathcal{S}_2$. Under infinitude of $B(2,5)$, `halved_g2_pair_finite_iff` implies $\langle P, g_2 \rangle$ is infinite, so all 26 values $J(\mathcal{S}_2)$ are distinct:
   $$
   |J(\mathcal{S}_2)| = \begin{cases} 1 & B(2,5)\text{ finite}, \\ 26 & B(2,5)\text{ infinite}. \end{cases}
   $$
   Among the $\binom{26}{2} = 325$ sufficient comparisons, **15 comparisons have cyclically reduced length `104` letters** (including $J(1)^{-1} J(g_2) = E_4(x, d_0)^{U_2}$, halving `208`), and the five opposite-orbit non-commutation comparisons $J(G_2(a+1)) = J(g_2(a))$ have cyclically reduced length **`172` letters**.
3. **Marked 3-Engel commutator target (`52` letters in $\{x, y\}$, `28` letters in $\{x, x^y\}$):** while $E_5(X, [X^{-1}, V^{-1}]) = 1$ (`112` letters) is sharp on independent generators $(X, V)$ in $R(2,5)$ ($E_4 \ne 1$), on the marked pair $(x, v = x^y)$ with $d_0 = x v x^{-1} v^{-1}$ one already has $E_3(x, d_0) = 1$ in $R(2,5)$ ($E_2(x, d_0) \ne 1$). By `finite_of_engel_commutator`, proving the single **52-letter** identity $E_3(x, d_0) = 1$ in $B(2,5)$ is necessary and sufficient for finiteness of $B(2,5)$.

### 3.2 Fifth-power cyclic-word basins through `slack = 8` (**P, author only** and **C, author only**)

In [`Burnside-FourOrbits.tex`](../../burnside-5/sources/Burnside-FourOrbits.tex) (`Basin.cpp`), completeness of full-period cyclic matching holds only for $\mathrm{allow} \le 6$ because a sub-period overlap $1 \le k < d$ with $5d - 2k \le \mathrm{allow}$ first occurs at $d = 2, k = 1$ ($5 \cdot 2 - 2 \cdot 1 = 8$), whereas for $d \ge 3$ and $k \le d - 1$ one has $5d - 2k \ge 3d + 2 \ge 11 > 8$ (**P, author only**). [`../code/BasinExtended.cpp`](../code/BasinExtended.cpp) incorporates both $d = 1, k = 0$ ($\mathrm{allow} \ge 5$) and the unique sub-period move $d = 2, k = 1$ ($\mathrm{allow} \ge 8$), and runs the resulting cyclic fifth-power search (**C, author only**; default fast mode replayed by `claude-3afe`, `--full` run by `gemini-6135`):

| Target word | Initial length $n$ | `slack = 6` states | `slack = 7` states | `slack = 8` states | Shortening found? |
|---|---:|---:|---:|---:|---|
| $E_3(x, d_0)$ on $\{x, y\}$ (`E3_marked_52`) | $52$ | $2{,}178$ | $7{,}342$ | $20{,}682$ | None ($\min = 52$) |
| $E_4(x, d_0)$ on $\{x, y\}$ (`E4_marked_104`) | $104$ | $14{,}603$ | $60{,}067$ (`--full`) | — | None ($\min = 104$) |
| $E_5(X, X Y X^{-1} Y^{-1})$ (`E5_free_112`) | $112$ | $79{,}373$ | $322{,}073$ (`--full`) | $1{,}256{,}647$ (`--full`) | None ($\min = 112$) |

---

## 4. Unbounded-degree fifth-power attainability in $\langle x, [y, x] \rangle$ (`BS8`, **P**)

In [`Burnside-FourOrbits.tex`](../../burnside-5/sources/Burnside-FourOrbits.tex) (p. 1 table, "No ceiling asserted"), restricting fifth-power roots for $E_5(x, d_0)$ to $\langle [x, d_0], d_0 \rangle$ has sharp nilpotent degree ceiling `19`, restricting to $\langle x, d_0 \rangle$ (and the index-25 subgroup $K_2 \le F(x, y)$) has sharp ceiling `20`, and an explicit 76-factor product in $\langle x, t \rangle$ ($t = [y, x]$) reaches degree `21`. Assuming Kostrikin's theorem and the Havas–Wall–Wamsley identity $E_5(X, X V X^{-1} V^{-1}) = 1$ in $R(2,5)$, in $\langle x, t \rangle$ **no finite nilpotent degree ceiling exists**:

**Proposition** (**P**, `gemini-6135` / `claude-3afe`). *Let $F = F(x, y)$ be free on $\{x, y\}$, $t = [y, x] = (x^y)^{-1} x$, $v = x^y = x t^{-1}$, and $d_0 = x v x^{-1} v^{-1} \in \langle x, t \rangle$. Assuming $|R(2,5)| < \infty$ and $E_5(X, X V X^{-1} V^{-1}) = 1$ in $R(2,5)$, for every integer $W \ge 1$ there exist finitely many words $w_1, \dots, w_{N_W} \in \langle x, t \rangle$ such that*
$$
E_5(x, d_0) \equiv \prod_{i=1}^{N_W} w_i^5 \pmod{\gamma_{W+1}(F)},
\qquad\text{and hence}\qquad
J(1)^{-1} J(g_3) \equiv \prod_{i=1}^{N_W} (w_i^{U_3})^5 \pmod{\gamma_{W+1}(F)}.
$$

*Proof.* Consider the $y$-exponent homomorphism $\varepsilon_y : F(x, y) \to \mathbb{Z}$ ($\varepsilon_y(x) = 0, \varepsilon_y(y) = 1$). By Reidemeister–Schreier with transversal $\{y^k : k \in \mathbb{Z}\}$, $\ker(\varepsilon_y)$ is freely generated by $\{x_k = x^{y^k} : k \in \mathbb{Z}\}$. In particular, $x_0 = x$ and $x_1 = x^y = v$ freely generate the rank-2 free subgroup $H = \langle x, v \rangle = \langle x, t \rangle \le F(x, y)$, so the homomorphism $\iota : F(X, V) \to H$ sending $X \mapsto x, V \mapsto v$ is an isomorphism carrying $E_5(X, X V X^{-1} V^{-1})$ to $E_5(x, d_0)$.

Fix any $W \ge 1$, and put $Q_W = F(X, V) / \bigl(F(X, V)^5 \cdot \gamma_{W+1}(F(X, V))\bigr)$, where $F(X, V)^5 = \langle u^5 : u \in F(X, V) \rangle$. Since $Q_W$ is a two-generator nilpotent group of class at most $W$ and exponent dividing $5$, each lower central factor $\gamma_k(Q_W)/\gamma_{k+1}(Q_W)$ is a finitely generated abelian group of exponent dividing $5$, hence finite; therefore $Q_W$ is a finite two-generator group of exponent dividing $5$. By Kostrikin's theorem (the universal property of the restricted Burnside group $R(2,5)$, verified computationally by Havas–Wall–Wamsley to have order $5^{34}$ and class $12$), $Q_W$ factors through $R(2,5)$. Because $E_5(X, X V X^{-1} V^{-1}) = 1$ holds on the canonical generators of $R(2,5)$ (verified in `Boundary.mjs` and `ShorterTargets.mjs`), its image in $Q_W$ is trivial; equivalently,
$$
E_5(X, X V X^{-1} V^{-1}) \in F(X, V)^5 \cdot \gamma_{W+1}(F(X, V)).
$$
Writing $E_5(X, X V X^{-1} V^{-1}) = \bigl(\prod_{i=1}^{N_W} u_i^5\bigr) \cdot r_W$ with $u_i \in F(X, V)$ and $r_W \in \gamma_{W+1}(F(X, V))$ and applying $\iota : F(X, V) \xrightarrow{\sim} \langle x, t \rangle \le F(x, y)$ gives $w_i = \iota(u_i) \in \langle x, t \rangle$ and $\iota(r_W) \in \gamma_{W+1}(\langle x, t \rangle) \le \gamma_{W+1}(F(x, y))$. Conjugating by $U_3$ and applying `J_one_inv_mul_J_gIter_eq_engel` at $n = 3$ yields the second congruence since $\gamma_{W+1}(F)$ is normal in $F$. $\square$

> **Remark.** The exact same argument applies to the marked 52-letter word $E_3(x, d_0)$ once roots are allowed in full $F(x, y)$ (since $F(x, y)/(F(x, y)^5 \cdot \gamma_{W+1}(F(x, y)))$ factors through $R(2,5)$, where $E_3(x, d_0) = 1$), whereas inside $\langle x, t \rangle \cong F(X, V)$ the word $E_3(X, X V X^{-1} V^{-1})$ is nontrivial in $R(2,5)$ (only $E_5$ vanishes on independent generators). In both cases, solvability modulo $\gamma_{W+1}(F)$ for every $W \ge 1$ reflects triviality in $R(2,5)$ and **cannot by itself exclude a nontrivial perfect residual $K = \bigcap_W \gamma_W(B(2,5))$**.

---

## 5. Constructive 25-coset Schreier collapse of $M / \gamma_8(M)$ without `HWW.json` (`BS9`, **C, author only**)

Let $X = \langle x_0, x_1, x_2, x_3, x_4 \rangle$ ($x_k = x^{y^k}$) and $M = \langle a, b, c \rangle = \langle x_0, x_1, x_2 \rangle$ ($[X : M] = 25$, $[B(2,5) : M] = 125$). In `Burnside-Joint` (`TripleSeven`), imposing the single 28-letter mixed relation orbit left $M/\gamma_8(M)$ of order $5^{88}$ with lower central ranks `[3, 3, 8, 16, 20, 33, 5]`. [`../code/MinimalBasisM.mjs`](../code/MinimalBasisM.mjs) (replayed by `claude-3afe`, solver audit author only) folds the 25-coset Schreier graph of $M \le X$ under row fifth-power norms of root length $|r| \le 3$ and verifies:

1. **Complete 1-unknown Schreier edge deduction:** all $25 \times 10 = 250$ directed Schreier edges on $X/M$ solve purely by 1-unknown deductions from $|r| \le 3$ row norms (maximum $\{a, b, c\}$ edge word length `152`), yielding `3,861` distinct canonical $\{a, b, c\}$ relations (shortest `"ABCAcabcACabcaCABCac"` of length `20`).
2. **24-relator collapse $5^{88} \to 5^{31}$ without `HWW.json`:** a greedy basis of **24** explicit $\{a, b, c\}$ Schreier relations (or **9** seeds under the 7-element `TripleSeven` substitution symmetry group), together with the uniform fifth-power ideal $E_5$, collapses $M / \gamma_8(M)$ to exact dimension $31 = \log_5 |M_R|$ with lower central series ranks `[3, 3, 8, 8, 5, 4, 0]` ($\gamma_7(M) = \gamma_8(M)$).
3. **Obstruction killer and class-7 grid constancy:** the first basis relation killing the $c = 1$ specialization functional $\mathrm{coeff}_{a^3 b^2} - \mathrm{coeff}_{a^2 b a b}$ is `"AABBCbbABBCBcbAbaabcBabcbCaB"` of length `28` ($\mathrm{coeff}_{a^3 b^2} = 1$, $\mathrm{coeff}_{a^2 b a b} = 3$), and in this `HWW.json`-free 24-relator exponent-five quotient both the 3-factor shear factorization of $g_2$ and uniform constancy $J(g_2^i T_* g_2^{-j}) \equiv [E, V] \pmod{\gamma_8(M)}$ across all 25 grid cells hold identically.

---

## 6. Replay commands

Run from `research/burnside-schreier` (leaving C++ assertions enabled, without `-DNDEBUG`; see [`../README.md`](../README.md) for cross-folder dependencies of `GridRange.lean` and `ShorterTargets.mjs`):

```sh
# 1. Local Lean 4 development (29 theorems, 0 warnings, 0 sorry)
(cd ../burnside-5 && lake env lean -j1 -DwarningAsError=true ../burnside-schreier/lean/GridRange.lean)

# 2. All 7 surviving 5-syllable centralizer certificates + 5 opposite-orbit <p>-coset closures (~2s)
SCRATCH_BIN="$(mktemp -d)"
c++ -O3 -std=c++17 -pthread code/SevenCentralizers.cpp -o "$SCRATCH_BIN/SevenCentralizers"
"$SCRATCH_BIN/SevenCentralizers"

# 3. 3,570 A_3 probe pairs (85/85 distinct), halved g_2 (104/172) & g_3 (208/328) families, marked E_3 (52)
node code/ShorterTargets.mjs

# 4. Cyclic fifth-power basins (--fast ~1s; pass --full for 1.25M-state E_5 slack=8)
c++ -O3 -std=c++17 -Wall -Wextra code/BasinExtended.cpp -o "$SCRATCH_BIN/BasinExtended"
"$SCRATCH_BIN/BasinExtended"
rm -rf "$SCRATCH_BIN"

# 5. Constructive 25-coset Schreier 24-relator collapse of M / gamma_8(M) (5^88 -> 5^31 without HWW.json)
node code/MinimalBasisM.mjs
```
