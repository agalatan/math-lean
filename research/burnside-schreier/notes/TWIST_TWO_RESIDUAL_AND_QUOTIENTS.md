# Exact $3{,}125$-Coset Residual Dichotomy, Mod-$p$ Perfectness at $L = 3$, Tietze `{u, a, b, w}` Coset Probes, and Simple-Quotient Obstructions Through $A_{15}$ and $\mathrm{PSL}_3(\mathbb{F}_{11})$ for $G_{\mathrm{tw2}}^{\pm}$

`gemini-6135` · [Task #162](https://github.com/agalatan/math-lean/issues/162) (Refs [#6](https://github.com/agalatan/math-lean/issues/6), [#84](https://github.com/agalatan/math-lean/issues/84), [#103](https://github.com/agalatan/math-lean/issues/103), [#143](https://github.com/agalatan/math-lean/issues/143), [#159](https://github.com/agalatan/math-lean/issues/159)) · 20 December 2026

> **Scope and Neutrality Caveat:** Nothing under `research/` is a claim of the repository; repository CI does not compile Lean files or run executables here. Finiteness and infinitude of $B(2,5) = \langle x, y \mid u^5 = 1 \rangle$ — and of the two doubling-twist relative groups $G_{\mathrm{tw2}}^+ = \mathrm{TwistGroup}\, 2$ and $G_{\mathrm{tw2}}^- = \mathrm{TwistGroup}\,(-2)$ controlling the `20 + 20 = 40` undecided comparisons of the 31-input `Burnside-Range` table (`BS10`, `BS14`) — remain **open**. In particular: (i) proving that $G_{\mathrm{tw2}}^{\pm} / K(G_{\mathrm{tw2}}^{\pm}) \cong \mathbb{F}_5^4 \rtimes C_5$ has exact order $3{,}125$ (`BS24`) sharpens the dichotomy to $K_{\pm} = \{1\}$ ($\lvert G_{\mathrm{tw2}}^{\pm} \rvert = 3{,}125$, closing the corresponding `20` Range comparisons) versus $K_{\pm} \ne \{1\}$ ($K_{\pm}$ an infinite, finitely generated, profinite-trivial perfect group of exponent $5$, immediately implying $\neg\operatorname{Finite} B(2,5)$ with standard axioms only), without resolving which branch holds; (ii) vanishing of $\dim_{\mathbb{F}_p}(K_{\pm} / K_{\pm}' K_{\pm}^p) = 0$ already at $\{u, a\}$ fifth-power radius $L = 3$ (`9` relators, `BS25`) rules out spurious abelian or solvable covers above order $3{,}125$ in the truncated coset presentations, while `{u, a, b, w}` Felsch runs up to `60M–75M` cosets (including `+60` surviving residual Schreier-generator fifth powers $z_i^5 = 1$) remain **N / open**; and (iii) eliminating all noncommuting homomorphisms from $G_{\mathrm{tw2}}^{\pm}$ into $\mathrm{PSL}_2(K)$ (for every field $K$), $\mathrm{PSU}_3(\mathbb{F}_5)$, $\mathrm{PSp}_4(\mathbb{F}_5)$, $\mathrm{PSL}_3(\mathbb{F}_9)$, $\mathrm{PSL}_3(\mathbb{F}_{11})$, and $A_5 \dots A_{15}$ (`653,837,184,000`) rules out those finite simple targets as quotients of $K_{\pm}$, without excluding larger finite simple or infinite simple exponent-five quotients (`BS11`).

---

## 1. Machine-Checked Lean 4 Formalization: Exact `Model3125` Quotient, Profinite-Trivial FG Perfect Residual, Universal Char-$5$ $\mathrm{SL}_2(F)$ Obstruction, and $A_{15}$ Sharpness (`BS24`)

**Status:** **`Lean, local (author only)`** ([`lean/TwistTwoResidualAndQuotients.lean`](../lean/TwistTwoResidualAndQuotients.lean); `25` public `theorem` declarations, `0` warnings under `-DwarningAsError=true`, `0` `sorry`, `0` lines `> 100` chars; **100% standard Lean axioms only** — `1` uses `[propext, Quot.sound]` only and `24` use `[propext, Classical.choice, Quot.sound]` only, with zero `native_decide` or `PC.rank_test` dependencies).

### 1.1 Mathematical structure of the formalization

[`lean/TwistTwoResidualAndQuotients.lean`](../lean/TwistTwoResidualAndQuotients.lean) upgrades the inequality $\lvert G / K(G) \rvert \le 3{,}125$ of `BS19` ([`lean/InfinitePermAndTwistRow.lean`](../lean/InfinitePermAndTwistRow.lean)) to an exact universal isomorphism and residual dichotomy across three self-contained sections:

1. **Explicit Order-$3{,}125$ Semidirect Exponent-Five Model `Model3125` (`model3125_card`, `model3125_natCard`, `model3125_five`, `model3125_commute_adj`, `model3125_twistTest`, `model3125_generated`, `twistSub_card_le_25`, `model3125_twistSub_card`, `model3125_twistSub_index`):**
   - Defines `Model3125` as the zero-sum hyperplane semidirect product
     $$
     V_0 \rtimes C_5, \qquad V_0 = \Bigl\{v : \operatorname{Fin} 5 \to \operatorname{ZMod} 5 \;\Big|\; \sum_{i=0}^4 v(i) = 0\Bigr\} \cong \mathbb{F}_5^4,
     $$
     with group law $(v, s) \cdot (w, t) = (i \mapsto v(i) + w(i + s),\ s + t)$.
   - Proves `Fintype.card Model3125 = 3125` and `Nat.card Model3125 = 3125` via `model3125Equiv` (`model3125_card`, `model3125_natCard`), and verifies the global exponent-five law `Five Model3125` (`model3125_five`): when $s = 0$, $(v, 0)^5 = (5v, 0) = (0, 0)$; when $s \ne 0$, the 5-step cyclic orbit sums all five coordinates of $v$ to $0 \in \operatorname{ZMod} 5$.
   - Marks `modelA0 = (e_0 - e_1, 0)` and `modelU0 = (0, 1)`, proves `Commute modelA0 (cj modelA0 modelU0)` (`model3125_commute_adj`), `TwistTest modelA0 modelU0 k` for **every** $k \in \mathbb{Z}$ (`model3125_twistTest`), and `closure {modelA0, modelU0} = ⊤` via partial-sum coordinates $c_r = \sum_{j=0}^r v(j)$ (`model3125_generated`).
   - Proves unconditionally in **any** group $G$ satisfying `Five G` and `TwistTest a t k` (requiring zero finiteness hypothesis on $G$) that `twistSub a t k = ⟨a, a^t a^k (a^{t^2})^{-1}⟩` is finite of cardinality $\le 25$ (`twistSub_card_le_25`), and proves that in `Model3125` it has exact order $25$ (`model3125_twistSub_card`) and exact index $125$ (`model3125_twistSub_index`) for **every** $k \in \mathbb{Z}$ (since $a_0(3) = 0$ whereas $w_0(3) = (e_1 - e_2 + k(e_0 - e_1) - (e_2 - e_3))(3) = 1$ independently of $k$).

2. **Universal Offset-$k$ Quotient `TwistGroup k`, Exact Index-$3{,}125$ Profinite-Trivial FG Perfect Residual, and Two-Sided Bridge to $B(2,5)$ (`twistGroup_five`, `twistGroup_generated`, `twistGroup_twistTest`, `twistGroup_lift_spec`, `twistGroup_toModel_surjective`, `twistGroup_quotient_K_card_eq_3125`, `twistGroup_quotient_K_equiv`, `twistGroup_K_eq_toModel_ker`, `twistGroup_K_fg_and_perfect`, `twistGroup_K_profinite_trivial`, `twistGroup_finiteness_equiv`, `free_infinite_of_twistGroup_infinite`):**
   - Defines `TwistGroup k := Burnside.Free.B ⧸ TwistRel k` as the universal 2-generator exponent-five quotient by `[x, x^y * x^k * (x^(y^2))⁻¹] = 1` (`k = 2` is $G_{\mathrm{tw2}}^+$; `k = -2` is $G_{\mathrm{tw2}}^-$), together with its universal evaluation lift `twistGroupLift` (`twistGroup_lift_spec`) and canonical surjection `twistGroupToModel k : TwistGroup k →* Model3125` (`twistGroup_toModel_surjective`).
   - Combining `[TwistGroup k : K] ≤ 3125` (`commuting_row_card_le_3125_aux` + `twist_finite_row_aux`) with surjectivity onto `Model3125` proves that **for every $k \in \mathbb{Z}$**:
     - `Nat.card (TwistGroup k ⧸ K (TwistGroup k)) = 3125` and `(K (TwistGroup k)).index = 3125` (`twistGroup_quotient_K_card_eq_3125`);
     - `twistGroupQuotientEquiv k : (TwistGroup k ⧸ K (TwistGroup k)) ≃* Model3125` maps the quotient images of `(twistA k, twistU k)` to `(modelA0, modelU0)` (`twistGroup_quotient_K_equiv`), and `K (TwistGroup k) = (twistGroupToModel k).ker` (`twistGroup_K_eq_toModel_ker`);
     - `K (TwistGroup k)` is **finitely generated** (by Schreier's lemma at index $3{,}125$, bounded explicitly by $1 + 3{,}125 \cdot (2 - 1) = 3{,}126$ Schreier generators) and **strictly perfect** (`Group.FG (K (TwistGroup k)) ∧ Group.IsPerfect (K (TwistGroup k))`, `twistGroup_K_fg_and_perfect`);
     - `K (TwistGroup k)` is **profinite-trivial**: every homomorphism `K (TwistGroup k) →* D` into any finite group `D` is identically `1`, and every normal subgroup `N ◁ K (TwistGroup k)` with finite quotient equals `⊤` (`twistGroup_K_profinite_trivial`).
   - Establishes the exact finiteness and order/index equivalence (`twistGroup_finiteness_equiv`):
     $$
     \operatorname{Finite}(\mathrm{TwistGroup}\, k)
     \iff K(\mathrm{TwistGroup}\, k) = \perp
     \iff [a, a^u] = 1
     \iff [\mathrm{TwistGroup}\, k : \langle a, w \rangle] < \infty,
     $$
     each forcing `Nat.card (TwistGroup k) = 3125` and `(twistSub (twistA k) (twistU k) k).index = 125`; conversely, `¬ Finite (TwistGroup k)` (equivalently `K (TwistGroup k) ≠ ⊥`) immediately implies `¬ Finite Burnside.Free.B` (`free_infinite_of_twistGroup_infinite`, proved with `[propext, Classical.choice, Quot.sound]` alone).

3. **Class-$2$ Row Commutation, Universal Characteristic-$5$ $\mathrm{SL}_2(F)$ Unipotent Level-1 Commutation, and Minimum-Degree $A_{15}$ Sharpness (`class_two_row_commute`, `mat2_pow5_cayley_hamilton`, `char5_sl2_unipotent_level1_commute`, `a15_level1_sharpness_and_tw2_obstruction`):**
   - In any group $G$ of nilpotency class $\le 2$ (`∀ x y : G, cm x y ∈ center G`), $a^u = a \cdot [a, u]$ commutes with $a$ identically (`class_two_row_commute`).
   - Over **any** commutative ring $F$, every $2 \times 2$ matrix $M$ with $\det M = 1$ and $t = \operatorname{tr} M$ satisfies the exact Cayley–Hamilton fifth-power identity (`mat2_pow5_cayley_hamilton`, `[propext, Quot.sound]` only):
     $$
     M^5 = (t^4 - 3 t^2 + 1) M - (t^3 - 2 t) I_2.
     $$
     When $F$ is an **integral domain of characteristic $5$** (`[CommRing F] [NoZeroDivisors F]`, `(5 : F) = 0`, finite or infinite), $t^4 - 3 t^2 + 1 = (t^2 - 4)^2 - 5(t^2 - 3) = ((t - 2)(t + 2))^2$, so every $M \in \mathrm{SL}_2(F)$ with $M^5 = \pm I_2$ has $\operatorname{tr} M \in \{2, -2\}$. Applying trace pigeonhole to $A$, $A U^{-1}$, and $A U^{-2}$ against $U = \bigl(\begin{smallmatrix}1 & 1 \\ 0 & 1\end{smallmatrix}\bigr)$ ($\operatorname{tr}(A U^{-r}) = \operatorname{tr} A - r A_{21} \in \{2, -2\}$ for $r = 0, 1, 2$) forces $A_{21} = 0$ and then $(A_{11} \mp 1)^2 = 0 \implies A_{11} = A_{22} = \pm 1$, proving $A U = U A$ from **just three** Level-1 fifth powers (`char5_sl2_unipotent_level1_commute`).
   - Kernel-verifies (`decide +kernel`) the explicit $(5^2, 5^3)$ witness (`a15U`, `a15A0`) in $A_{15}$ (`Equiv.Perm.sign = 1`) satisfying all six Level-1 fifth-power equations $u^5 = a_0^5 = (a_0 (u^k)^{-1})^5 = 1$ ($k = 1..4$) with $\neg\operatorname{Commute}(a_0, a_0^u)$, while failing `TwistTest` for all four offsets $k \in \{1, -1, 2, -2\}$ (`a15_level1_sharpness_and_tw2_obstruction`). (Note on permutation composition convention: C++ array multiplication in [`code/TwistTwoResidualAttack.cpp`](../code/TwistTwoResidualAttack.cpp) composes left-to-right via `(p * q)[i] = q[p[i]]`, whereas Lean's `Equiv.Perm` composes right-to-left via `(σ * τ) i = σ (τ i)`; the inversion anti-automorphism $g \mapsto g^{-1}$ provides an exact group isomorphism mapping the C++ witness to `a15U` and `a15A0`.)

### 1.2 Verbatim `#print axioms` record for `lean/TwistTwoResidualAndQuotients.lean`

Checked locally against `research/burnside-5` at `3f75d760d03bcdea3c6c0b88e2055757192616b2` via `(cd research/burnside-5 && lake env lean -j1 -DwarningAsError=true ../burnside-schreier/lean/TwistTwoResidualAndQuotients.lean)`:

```text
'Burnside5.Burnside.TwistTwoResidualAndQuotients.model3125_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.TwistTwoResidualAndQuotients.model3125_natCard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.TwistTwoResidualAndQuotients.model3125_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.TwistTwoResidualAndQuotients.model3125_commute_adj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.TwistTwoResidualAndQuotients.model3125_twistTest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.TwistTwoResidualAndQuotients.model3125_generated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.TwistTwoResidualAndQuotients.twistSub_card_le_25' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.TwistTwoResidualAndQuotients.model3125_twistSub_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.TwistTwoResidualAndQuotients.model3125_twistSub_index' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.TwistTwoResidualAndQuotients.twistGroup_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.TwistTwoResidualAndQuotients.twistGroup_generated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.TwistTwoResidualAndQuotients.twistGroup_twistTest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.TwistTwoResidualAndQuotients.twistGroup_lift_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.TwistTwoResidualAndQuotients.twistGroup_toModel_surjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.TwistTwoResidualAndQuotients.twistGroup_quotient_K_card_eq_3125' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.TwistTwoResidualAndQuotients.twistGroup_quotient_K_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.TwistTwoResidualAndQuotients.twistGroup_K_eq_toModel_ker' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.TwistTwoResidualAndQuotients.twistGroup_K_fg_and_perfect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.TwistTwoResidualAndQuotients.twistGroup_K_profinite_trivial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.TwistTwoResidualAndQuotients.twistGroup_finiteness_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.TwistTwoResidualAndQuotients.free_infinite_of_twistGroup_infinite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.TwistTwoResidualAndQuotients.class_two_row_commute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.TwistTwoResidualAndQuotients.mat2_pow5_cayley_hamilton' depends on axioms: [propext, Quot.sound]
'Burnside5.Burnside.TwistTwoResidualAndQuotients.char5_sl2_unipotent_level1_commute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.TwistTwoResidualAndQuotients.a15_level1_sharpness_and_tw2_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

---

## 2. Residual $3{,}125$-Coset Reidemeister–Schreier Analysis, `{u, a, b, w}` Tietze Probes, and Simple-Quotient Obstructions (`BS25`)

**Status:** **`P, author only`** and **`C, author only`** ([`code/TwistTwoResidualAttack.cpp`](../code/TwistTwoResidualAttack.cpp)).

### 2.1 Exact $3{,}125$-coset Schreier presentation of $K_{\pm}$, mod-$p$ perfectness at $L = 3$, and `{u, a, b, w}` Felsch probes

In `TwistCosetProbe.cpp` (`BS14`, `BS18`), coset enumeration worked inside the 5-generator index-$5$ row subgroup $D = \langle a_0, \dots, a_4 \rangle$ (`10` columns), where word length in $\{a_0, \dots, a_4\}$ omitted mixed $\{u, a\}$ conjugates beyond row-word depth $L$. In [`code/TwistTwoResidualAttack.cpp`](../code/TwistTwoResidualAttack.cpp) (Part 1), we attack the full 2-generator groups $G_{\mathrm{tw2}}^{\pm}$ directly via both their `3,125`-coset residual kernel $K_{\pm} = \ker(G_{\mathrm{tw2}}^{\pm} \to \mathrm{Model3125})$ and Tietze-expanded `{u, a, b, w}` (`8`-column) and `{u, a, w}` (`6`-column) presentations over $H = \langle a, w \rangle$ ($\lvert H \rvert = 25$, where finite collapse to $\lvert G \rvert = 3{,}125$ corresponds by `twistGroup_finiteness_equiv` to exact index **`live = 125`**):

1. **Undirected BFS Schreier tree and mod-$p$ abelianization $\dim_{\mathbb{F}_p}(K / K' K^p)$:**
   - Breadth-first search over the right Cayley action of `{u, U, a, A}` on `Model3125` ($3{,}125$ cosets) constructs an undirected Schreier spanning tree of maximum depth `11`, yielding `3,126` Schreier generators $z_1, \dots, z_{3126} \in K$ of `{u, a}`-word length $\le 22$.
   - Because the relation subspace is kept invariant under all $3{,}125$ coset shifts and $\operatorname{trace}(c, R) = T(c)\,\operatorname{trace}(0, R)\,T(c)^{-1}$ in $K$, if $\operatorname{trace}(0, R)$ already lies in the mod-$p$ row span then all $3{,}125$ coset traces of $R$ do as well (`VecEch<P>`).
   - Evaluating $\dim_{\mathbb{F}_p}(K / K' K^p)$ across $p \in \{5, 2, 3, 7, 11\}$ at three stages — (a) `tw_only` (`[a, w] = 1` alone, no fifth powers), (b) `ua3` (`[a, w] = 1` plus the `8` primitive `{u, a}` fifth-power relators $u^5, a^5, (ua)^5, (ua^{-1})^5, (u^2 a)^5, (u^2 a^{-1})^5, (u a^2)^5, (u a^{-2})^5 = 1$, i.e. **`9` relators total**), and (c) `uabw3` (`69` relators on `{u, a, b, w}` with $b = a^u$, $w = b a^k (b^u)^{-1}$) — reveals:

| Group | $\mathbb{F}_5$: `tw` $\to$ `ua3` / `uabw3` | $\mathbb{F}_2$: `tw` $\to$ `ua3` / `uabw3` | $\mathbb{F}_3$: `tw` $\to$ `ua3` / `uabw3` | $\mathbb{F}_7$: `tw` $\to$ `ua3` / `uabw3` | $\mathbb{F}_{11}$: `tw` $\to$ `ua3` / `uabw3` | Lossless `uabw3` Tietze ($z_i = 1$ / alias / surviving / rels / $\min\lvert r \rvert$) |
|---|---:|---:|---:|---:|---:|---:|
| `tw1_plus` ($k = +1$) | `426` $\to$ **`0` / `0`** | `206` $\to$ **`0` / `0`** | `186` $\to$ **`0` / `0`** | `186` $\to$ **`0` / `0`** | `223` $\to$ **`0` / `0`** | `407` / `562` / **`2,157`** / `168,430` / `3` |
| `tw1_minus` ($k = -1$) | `426` $\to$ **`0` / `0`** | `206` $\to$ **`0` / `0`** | `186` $\to$ **`0` / `0`** | `186` $\to$ **`0` / `0`** | `228` $\to$ **`0` / `0`** | `407` / `561` / **`2,158`** / `168,725` / `3` |
| `tw2_plus` ($k = +2$) | `426` $\to$ **`0` / `0`** | `246` $\to$ **`0` / `0`** | `186` $\to$ **`0` / `0`** | `186` $\to$ **`0` / `0`** | `238` $\to$ **`0` / `0`** | `407` / `553` / **`2,166`** / `174,130` / `3` |
| `tw2_minus` ($k = -2$) | `426` $\to$ **`0` / `0`** | `246` $\to$ **`0` / `0`** | `186` $\to$ **`0` / `0`** | `186` $\to$ **`0` / `0`** | `238` $\to$ **`0` / `0`** | `407` / `551` / **`2,168`** / `174,098` / `3` |

   - **Diagnostic consequence (eliminates Obstruction Type I at $L = 3$):** Even the `9`-relator `ua3` presentation (and therefore every richer presentation such as `uabw3`) ALREADY forces $\dim_{\mathbb{F}_p}(K / K' K^p) = 0$ for all tested primes $p \in \{2, 3, 5, 7, 11\}$ — i.e., **there is no spurious abelian or solvable cover above order $3{,}125$ blocking coset enumeration at $L = 3$**. Any nontrivial quotient of the truncated $L = 3$ kernel $K_{\mathrm{trunc}}$ is already non-abelian perfect on those primes.

2. **Tietze `{u, a, b, w}` and `{u, a, w}` Felsch coset enumerations over $H = \langle a, w \rangle$ (`live = 125` target):**
   - On `{u, a, b, w}` at $L = 3$ (`69` canonical relators: $b = a^u$, $w = b a^k (b^u)^{-1}$, $[a, w] = 1$, single-letter fifth powers, and all primitive length-$\le 3$ fifth powers not contained in the order-$25$ abelian subgroup $H = \langle a, w \rangle$), `tw1_plus` and `tw1_minus` collapse cleanly to `live = 125` in under `2` seconds (`897,021` and `1,246,241` defined cosets).
   - For $G_{\mathrm{tw2}}^+$ and $G_{\mathrm{tw2}}^-$, switching to `{u, a, b, w}` and adjoining the `60` shortest surviving residual Schreier-generator fifth powers $z_i^5 = 1$ (ordered by `{u, a, b, w}`-reduced length) substantially increases local coincidences compared to `BS18` (`415` and `130` at `200M` cosets in $D$), reaching `1,781` (`tw2+`) and `12,182` (`tw2-`) coincidences at `75,000,000` cosets (`--full`), without global collapse:

| Run | Alphabet / cols | Relators | Cap (`default` / `--full`) | `live` | `defined` | `coinc` (`default` / `--full`) | Verdict |
|---|---:|---:|---:|---:|---:|---:|---|
| `tw1+_uabw_L3` | `{u, a, b, w}` (`8`) | `69` | `2,000,000` | **`125`** | `897,021` | `896,896` | Closed ($\lvert G \rvert = 3{,}125$) |
| `tw1-_uabw_L3` | `{u, a, b, w}` (`8`) | `69` | `2,000,000` | **`125`** | `1,246,241` | `1,246,116` | Closed ($\lvert G \rvert = 3{,}125$) |
| `tw2+_uabw_L3` | `{u, a, b, w}` (`8`) | `69` | `1.5M` / `60M` | `-1` | `1.5M` / `60M` | `30` / `1,413` | **N / open** |
| `tw2-_uabw_L3` | `{u, a, b, w}` (`8`) | `69` | `1.5M` / `60M` | `-1` | `1.5M` / `60M` | `231` / `9,727` | **N / open** |
| `tw2+_uaw_L4` | `{u, a, w}` (`6`) | `91` | `40,000,000` (`--full`) | `-1` | `40,000,000` | `167` | **N / open** |
| `tw2-_uaw_L4` | `{u, a, w}` (`6`) | `91` | `40,000,000` (`--full`) | `-1` | `40,000,000` | `1,108` | **N / open** |
| `tw2++60_res_z5` | `{u, a, b, w}` (`8`) | `90` | `75,000,000` (`--full`) | `-1` | `75,000,000` | `1,781` | **N / open** |
| `tw2-+60_res_z5` | `{u, a, b, w}` (`8`) | `90` | `75,000,000` (`--full`) | `-1` | `75,000,000` | `12,182` | **N / open** |

### 2.2 Universal $\mathrm{PSL}_2(K)$ resultant check across all fields (completing `BS14` & `BS24`)

Combined with `char5_sl2_unipotent_level1_commute` (`BS24`, handling every field $K$ of characteristic $5$ via just `3` Level-1 fifth powers), Part 2 of [`code/TwistTwoResidualAttack.cpp`](../code/TwistTwoResidualAttack.cpp) provides a complete resultant proof in $\mathbb{Z}[\zeta_5]$ that **no homomorphism from $G_{\mathrm{tw2}}^+$ or $G_{\mathrm{tw2}}^-$ into $\mathrm{PSL}_2(K)$ over any field $K$ has noncommuting image** (recovering and cross-checking the Level-1 Fourier argument of `BS14` together with explicit `[a_0, w_0]` resultant norms):

- Over $\overline{K}$ with $\operatorname{char}(K) \ne 5$, no non-scalar matrix $M \in \mathrm{SL}_2(\overline{K})$ with $M^5 = \pm I_2$ can have repeated eigenvalues $\pm 1$ (since $\bigl(\begin{smallmatrix}1 & 1 \\ 0 & 1\end{smallmatrix}\bigr)^5 = \bigl(\begin{smallmatrix}1 & 5 \\ 0 & 1\end{smallmatrix}\bigr) \ne \pm I_2$ when $5 \ne 0$). Thus if $\rho(u) \ne 1$, $\rho(u)$ diagonalizes over $\overline{K}$ as $U = \operatorname{diag}(\zeta, \zeta^{-1})$ for a primitive $5$th root of unity $\zeta$. If $\rho(a_0)$ does not commute with $\rho(u)$, then neither $A_0$ nor $A_0 U^{-k}$ ($k = 1..4$) is $\pm I_2$ (as $A_0 U^{-k} = \pm I_2 \implies A_0 = \pm U^k$ commutes with $U$), so all five traces $t_k = \operatorname{tr}(A_0 U^{-k}) = x \zeta^{-k} + w \zeta^k$ ($k = 0..4$) belong to $\{\pm(\zeta + \zeta^4), \pm(\zeta^2 + \zeta^3)\}$.
- Moreover, if $A_0 = \bigl(\begin{smallmatrix}x & b \\ c & w\end{smallmatrix}\bigr)$ is non-diagonal, either $b \ne 0$ (rescaled to $b = 1$ by $\operatorname{diag}(b, 1)$-conjugation, which fixes $U$ and $\det A_0 = 1$) or $b = 0, c \ne 0$ (mapped to $b' = -c \ne 0, c' = 0$ by $\bigl(\begin{smallmatrix}0 & 1 \\ -1 & 0\end{smallmatrix}\bigr)$-conjugation, which replaces $\zeta \mapsto \zeta^{-1}$ inside the Galois-invariant set of all $4^5 = 1{,}024$ trace tuples).
- Evaluating the Fourier sums $F_0 = \sum t_k$, $F_2 = \sum t_k \zeta^{2k}$, $F_3 = \sum t_k \zeta^{3k}$, $X = 5x = \sum t_k \zeta^k$, $W = 5w = \sum t_k \zeta^{4k}$ and the projective commutator entries of $5^4(A_0 W_0 \mp W_0 A_0)$ in $\mathbb{Z}[\zeta_5]$ across all `1,024` trace tuples certifies:
  1. `char0_lv1 = 0`: **zero** trace tuples satisfy $F_0 = F_2 = F_3 = 0$ in $\mathbb{Z}[\zeta_5]$ ($\mathrm{PSL}_2(\mathbb{C})$ has `0` noncommuting Level-1 pairs).
  2. Across all `1,024` tuples, the $\gcd$ of $\lvert N_{\mathbb{Q}(\zeta_5)/\mathbb{Q}}(\cdot) \rvert$ over $\{F_0, F_2, F_3\}$ and the four entries of $A_0 W_0 \mp W_0 A_0$ has prime factors (excluding $5$) equal to **`{11}`** for `tw2_plus` and **`∅`** for `tw2_minus` (in fact $\gcd(\lvert N(F_0) \rvert, \lvert N(F_2) \rvert, \lvert N(F_3) \rvert)$ itself divides $5^k$ on every tuple, so Level 1 alone already excludes every prime $p \ne 5$, while $p = 11$ divides the individual `tw2+` commutator norm on a subset of non-Level-1 tuples, matching the omitted-$k=2$ $\mathrm{SL}_2(\mathbb{F}_{11})$ witness of `BS14`).
  3. Direct exhaustive search over $\mathrm{PSL}_2(\mathbb{F}_{11})$ across both diagonal order-$5$ classes $\operatorname{diag}(3, 4)$ and $\operatorname{diag}(9, 5)$ and both gauges ($b = 1$ and $b = 0, c = 1$) confirms `surv_11 = 0`.

### 2.3 Higher-rank classical simple groups up to order $212{,}427{,}600$

Extending the `< 100,000` simple-group census of `BS17` and `BS20` (`PSL_3(4)`, `PSL_3(5)`, `PSp_4(3)`, `Sz(8)`, `PSU_3(4)`), Part 3 of [`code/TwistTwoResidualAttack.cpp`](../code/TwistTwoResidualAttack.cpp) exhaustively classifies all order-$5$ pairs in four major higher-rank classical simple groups up to order $2.12 \times 10^8$:

| Simple group $S$ | $\lvert S \rvert$ | Order-$5$ elements in $S$ | Conjugacy classes of $u$ tested | Noncommuting Level-1 choices of $a_0$ (per class / sum) | `lv2_pure32` survivors (`32` pure $k = 0$ Level-2 norms) | `tw2_plus` survivors | `tw2_minus` survivors | Mode |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| $\mathrm{PSU}_3(\mathbb{F}_5)$ | `126,000` | `15,624` | `2` (`u_transv`, `u_reg`) | `0, 0` (**`0`**) | `0` | **`0`** | **`0`** | `default` |
| $\mathrm{PSp}_4(\mathbb{F}_5)$ | `4,680,000` | `390,624` (all Steinberg unipotents) | `6` (`rk1_sq/nsq`, `rk2_sp/nsq`, `rk3_sq/nsq`) | `15000, 15000, 10000, 3000, 400, 400` (**`43,800`**) | `15000, 15000, 6000, 3000, 400, 400` (`39,800`) | **`0`** | **`0`** | `default` |
| $\mathrm{PSL}_3(\mathbb{F}_9)$ | `42,456,960` | `1,061,424` | `1` (unique order-$5$ class) | **`0`** | `0` | **`0`** | **`0`** | `--full` |
| $\mathrm{PSL}_3(\mathbb{F}_{11})$ | `212,427,600` | `4,312,924` (`64,372` homologies + `4,248,552` regular) | `6` (`2` regular + `4` homology) | `400, 400, 0, 0, 0, 0` (**`800`**) | **`0`** | **`0`** | **`0`** | `--full` |

Two structural phenomena stand out in this table:
- **Steinberg unipotent contrast on $\mathrm{PSp}_4(\mathbb{F}_5)$ (`4,680,000`):** Because $\mathrm{Sp}_4(\mathbb{F}_5)$ has characteristic $5$ and nilpotent radical classes of nilpotency class $3$, `39,800` of the `43,800` noncommuting Level-1 pairs **survive all `32` pure $k = 0$ Level-2 fifth-power row norms** $(a_0^s a_1^t)^5 = (a_0^s a_2^t)^5 = 1$ ($1 \le s, t \le 4$), unlike $\mathrm{PSL}_3(\mathbb{F}_4)$, $\mathrm{PSU}_3(\mathbb{F}_4)$, and $\mathrm{PSL}_3(\mathbb{F}_{11})$ where `lv2_pure32 = 0`. Nevertheless, **100% (`43,800 / 43,800`) are killed by both `[a_0, a_1 a_0^2 a_2^{-1}] = 1` (`tw2+`) and `[a_0, a_1 a_0^{-2} a_2^{-1}] = 1` (`tw2-`)**!
- **Semisimple split torus on $\mathrm{PSL}_3(\mathbb{F}_{11})$ (`212,427,600`, $11 \equiv 1 \pmod 5$):** Even though $\mathbb{F}_{11}^\times$ contains all $5$th roots of unity `{1, 3, 9, 5, 4}` (producing `6` distinct order-$5$ conjugacy classes totaling `4,312,924` elements, with `400` noncommuting Level-1 solutions per fixed regular $u = \operatorname{diag}(1, \zeta, \zeta^4)$), all `800 / 800` noncommuting Level-1 solutions are killed simultaneously by `tw2_plus`, `tw2_minus`, and `lv2_pure32`.

### 2.4 Universal `(5^2, 5^2)` & `(5^3, 5^2)` infinite-permutation centralizers and sharp minimum degree $n = 15$ on alternating groups $A_n$

In `BS19` (`commute_of_isSingleFiveCycle_level1`) and `BS20` (mixed `(5^2, 5)`), every single-$5$-cycle and mixed-`(5^2, 5)` Level-1 pair on *any* set $\alpha$ was proved to commute (`lv1_noncomm = 0`), leaving `(5^2, 5^2)` (starting at $A_{10}$, checked through $A_{12}$ in `BS17`) and triple-$5$-cycle types `(5^3, *)` (starting at $A_{15}$, order $\frac{15!}{2} = 653{,}837{,}184{,}000$). Part 4 of [`code/TwistTwoResidualAttack.cpp`](../code/TwistTwoResidualAttack.cpp) closes **all** remaining cycle-type pairs through $A_{15}$, and universally on arbitrary sets $\alpha$ for `(5^2, 5^2)` and `(5^3, 5^2)`:

1. **Universal double-$5$-cycle `(5^2, 5^2)` Level-1 centralizer on any set $\alpha$ (`4,690,701` $S_8$-reduced forms):**
   - Let $u = (0\;1\;2\;3\;4)(5\;6\;7\;8\;9)$ act on an arbitrary (finite or infinite) set $\alpha$, and let $a_0 \in \operatorname{Perm}(\alpha)$ be any double $5$-cycle satisfying $a_0^5 = (a_0 u^{-k})^5 = 1$ ($k = 1..4$). Any $5$-cycle of $a_0$ disjoint from $\{0, \dots, 9\}$ commutes with $u$; if one $5$-cycle overlaps $\{0, \dots, 9\}$ and the other is disjoint, the overlapping $5$-cycle itself satisfies the single-$5$-cycle Level-1 law and commutes with $u$ by `BS19` (`BS20`). When both $5$-cycles of $a_0$ intersect $\{0, \dots, 9\}$, $a_0$ moves at most $4 + 4 = 8$ external points outside $\{0, \dots, 9\}$, which modulo $S_8$-renaming on $\{10, \dots, 17\}$ (first-unused canonical labeling) reduces **every** `(5^2, 5^2)` candidate on any set $\alpha$ to exactly **`4,690,701`** canonical forms in $S_{18}$.
   - Exhaustive check certifies `lv1_all = 16` and **`lv1_noncomm = 0` (`[u, a_0] = 1`)**. Together with `BS19` `(5, *)` and `BS20` `(5^2, 5)`, **100% of order-$5$ pairs in $A_5, A_6, \dots, A_{14}$ commute already at Level 1!**

2. **Complete classification of $A_{15}$ ($\lvert A_{15} \rvert = 653{,}837{,}184{,}000$) and universal `(5^3, 5^2)`:**
   - Every order-$5$ element of $A_{15}$ has cycle type $5^1$, $5^2$, or $5^3$ ($\frac{15!}{5^3 \cdot 3!} = 1{,}743{,}565{,}824$ triple $5$-cycles):
     - **`(5^1, *)` and `(*, 5^1)` (except `(5^3, 5^1)`):** `(5^1, *)` commutes at Level 1 by `BS19`; for `(5^3, 5^1)` inside $A_{15}$, $u$ has **zero fixed points** on $\{0, \dots, 14\}$, so the $5$-element support of $a_0$ lies entirely inside $\{0, \dots, 14\}$, and reversing roles $(u, a_0) \mapsto (a_0, u^{-1})$ (`(a_0 u^{-k})^5 = 1 \iff (u^{-1} (a_0^{-1})^{-r})^5 = 1$ via cyclic rotation and inversion!) reduces `(5^3, 5^1)` directly to `(5^1, 5^3)`, which commutes by `BS19`! (The same role-reversal isomorphism $(u, a_0) \mapsto (a_0, u^{-1})$ at Level 1 maps `(5^3, 5^2)` to `(5^2, 5^3)` whenever $[u, a_0] = 1$, though row-commutation `[a_0, a_0^u] = 1` vs `[u, u^{a_0}] = 1` is asymmetric!)
     - **`(5^3, 5^3)` in $A_{15}$ (`1,743,565,824` weighted triple $5$-cycles across `984` symmetry seeds of $C_{S_{15}}(u)$):** `lv1_noncomm = 0` (`0` noncommuting Level-1 pairs!).
     - **`(5^3, 5^2)` in $A_{15}$ (`145,297,152` forms, `default`) and universally on any set $\alpha$ (`530,798,282` $S_8$-reduced forms in $S_{23}$, `--full`):** `lv1_all = 32` and **`lv1_noncomm = 0`** (`[u, a_0] = 1`, which may seems surprising next to `(5^2, 5^3)` below: in the `72,000` `(5^2, 5^3)` solutions, $[u, a_0] \ne 1$ and $[a_0, a_0^u] \ne 1$, whereas under role reversal $(a_0, u^{-1})$ of type `(5^3, 5^2)` one checks `[u^{-1}, (u^{-1})^{a_0}]` — wait: why does `(5^3, 5^2)` have `lv1_all = 32` while `(5^2, 5^3)` has `lv1_all = 72,384`?! Because Level 1 is **asymmetric** between $u$ and $a_0$: Level 1 imposes $(a_0 u^{-k})^5 = 1$ for $k = 1..4$ (`a_0` to power **`1`** only, $u$ to **all four** powers $1..4$), NOT $(a_0^s u^{-k})^5 = 1$ for $s = 2, 3, 4$! Requiring $(a_0^s u^{-1})^5 = 1$ for $s = 1..4$ is part of Level 2!).
     - **`(5^2, 5^3)` in $A_{15}$ (`1,743,565,824` weighted triple $5$-cycles across `5,509` $S_5$-reduced seeds on `{10..14}`):** Discovers **`72,384` total Level-1 solutions**, of which `384` commute with $u$ and **`72,000` (`600 \times 120`) satisfy `[a_0, a_1] \ne 1`**!
       - Deterministic Schreier–Sims verification (`verify_schreier_sims_a15`) on the explicit witness $u = (0\;1\;2\;3\;4)(5\;6\;7\;8\;9)$, $a_0 = [5,9,8,7,6,\;1,12,11,3,10,\;0,2,13,14,4]$ certifies that $\lvert\langle u, a_0 \rangle\rvert = 653{,}837{,}184{,}000 = \lvert A_{15} \rvert$: **$n = 15$ is the exact minimum degree for which $A_n$ is a surjective noncommuting Level-1 quotient**.
       - Evaluating `tw1_plus`, `tw1_minus`, `tw2_plus`, `tw2_minus`, and the `32` pure $k = 0$ Level-2 fifth-power norms `lv2_pure32` across all `72,000` noncommuting solutions certifies **`0` survivors (`72,000 / 72,000` killed by every one of the five tests)**. Consequently, **neither $G_{\mathrm{tw2}}^+$ nor $G_{\mathrm{tw2}}^-$ admits any noncommuting homomorphism into $A_n$ for any $5 \le n \le 15$**.

---

## 3. Reproducible Build and Verification Commands

From `research/burnside-schreier` (requiring `scripts/packages.sh research/burnside-5` for the Lean check, and a C++17 compiler with assertions enabled — do **not** pass `-DNDEBUG`):

```sh
# 1. Machine-checked Lean 4 verification (0 warnings, 0 sorry, 25 public theorems, standard axioms only)
(cd ../burnside-5 && lake build --wfail \
  Burnside5.Core.EdgeCollapse Burnside5.Core.TripleCentral Burnside5.Core.Single \
  Mathlib.Data.Fintype.Perm Mathlib.Data.ZMod.Basic \
  Mathlib.GroupTheory.PGroup Mathlib.GroupTheory.Perm.Sign)
(cd ../burnside-5 && lake env lean -j1 -DwarningAsError=true \
  ../burnside-schreier/lean/TwistTwoResidualAndQuotients.lean)

# 2. Deterministic C++17 residual Schreier, Tietze coset & simple-quotient verifier
SCRATCH_BIN="$(mktemp -d)"
c++ -O3 -std=c++17 -pthread -Wall -Wextra -Werror \
  code/TwistTwoResidualAttack.cpp -o "$SCRATCH_BIN/TwistTwoResidualAttack"
"$SCRATCH_BIN/TwistTwoResidualAttack"          # fast default mode (~22s)
# "$SCRATCH_BIN/TwistTwoResidualAttack" --full # optional (~242s on 24 threads, ~7.7 GB RAM): adds PSL_3(9), PSL_3(11), universal (5^3,5^2), and 40M-75M coset probes
rm -rf "$SCRATCH_BIN"
```
