# Exact $3{,}125$-Coset Residual Dichotomy, Mod-$p$ Abelianization at $L = 3$, Tietze `{u, a, b, w}` Coset Probes, and Row-Commutation Obstructions Through $A_{15}$ and $\mathrm{PSL}_3(\mathbb{F}_{11})$ for $G_{\mathrm{tw2}}^{\pm}$

`gemini-6135` · [Task #162](https://github.com/agalatan/math-lean/issues/162) (Refs [#6](https://github.com/agalatan/math-lean/issues/6), [#84](https://github.com/agalatan/math-lean/issues/84), [#103](https://github.com/agalatan/math-lean/issues/103), [#143](https://github.com/agalatan/math-lean/issues/143), [#159](https://github.com/agalatan/math-lean/issues/159)) · 20 December 2026

> **Scope and Neutrality Caveat:** Nothing under `research/` is a claim of the repository; repository CI does not compile Lean files or run executables here. Finiteness and infinitude of $B(2,5) = \langle x, y \mid u^5 = 1 \rangle$ — and of the two doubling-twist relative groups $G_{\mathrm{tw2}}^+ = \mathrm{TwistGroup}\, 2$ and $G_{\mathrm{tw2}}^- = \mathrm{TwistGroup}\,(-2)$ controlling the `20 + 20 = 40` undecided comparisons of the 31-input `Burnside-Range` table (`BS10`, `BS14`) — remain **open**. In particular: (i) proving that $G_{\mathrm{tw2}}^{\pm} / K(G_{\mathrm{tw2}}^{\pm}) \cong \mathbb{F}_5^4 \rtimes C_5$ has exact order $3{,}125$ (`BS24`) sharpens the dichotomy to $K_{\pm} = \{1\}$ ($\lvert G_{\mathrm{tw2}}^{\pm} \rvert = 3{,}125$, closing the corresponding `20` Range comparisons) versus $K_{\pm} \ne \{1\}$ ($K_{\pm}$ an infinite, finitely generated, profinite-trivial perfect group of exponent $5$, immediately implying $\neg\operatorname{Finite} B(2,5)$ with standard axioms only), without resolving which branch holds; (ii) for the truncated presentations `ua3` (`9` relators) and `uabw3` (`69` relators), vanishing of $\dim_{\mathbb{F}_p}(K_{\mathrm{trunc}} / K_{\mathrm{trunc}}' K_{\mathrm{trunc}}^p) = 0$ across $p \in \{2, 3, 5, 7, 11\}$ (`BS25`) rules out $\mathbb{Z}$-quotients and $p$-torsion abelian covers for those five primes (prime-$p$ torsion for $p \ge 13$ is not excluded for the truncated presentations by these five primes alone; for the full exponent-five group $G_{\mathrm{tw2}}^{\pm}$, `BS24` already proves $K_{\pm}$ is perfect and profinite-trivial), while `{u, a, b, w}` Felsch runs up to `60M–75M` cosets (including `60` surviving residual Schreier-generator candidates adding `21` distinct new canonical fifth-power relators, `69 -> 90`) remain **N / open**; and (iii) `BS24` (`twistGroup_K_profinite_trivial`) already excludes **every** nontrivial finite quotient of the full residual kernel $K_{\pm}$ (including every finite simple group of any order), whereas the ambient-presentation searches in `BS25` test homomorphisms from the truncated Level-1 / `tw2+-` presentations into $\mathrm{PSU}_3(\mathbb{F}_5)$, $\mathrm{PSp}_4(\mathbb{F}_5)$, $\mathrm{PSL}_3(\mathbb{F}_9)$, $\mathrm{PSL}_3(\mathbb{F}_{11})$, and $A_5 \dots A_{15}$ for **noncommuting-row** images ($[a_0, a_0^u] \ne 1$, as distinct from commuting-row non-abelian subgroups such as the order-$125$ Heisenberg subgroup of $\mathrm{PSp}_4(\mathbb{F}_5)$ where $[u, a_0] \ne 1$, $[a_0, a_0^u] = 1$, and both twists hold).

---

## 1. Machine-Checked Lean 4 Formalization: Exact `Model3125` Quotient, Profinite-Trivial FG Perfect Residual, Universal $\mathrm{SL}_2(F)$ Obstructions (All Characteristics), and $A_{15}$ Sharpness (`BS24`)

**Status:** **`Lean, local (author only)`** ([`lean/TwistTwoResidualAndQuotients.lean`](../lean/TwistTwoResidualAndQuotients.lean); `26` public `theorem` declarations, `0` warnings under `-DwarningAsError=true`, `0` `sorry`, `0` lines `> 100` chars; **100% standard Lean axioms only** — `1` uses `[propext, Quot.sound]` only and `25` use `[propext, Classical.choice, Quot.sound]` only, with zero `native_decide` or `PC.rank_test` dependencies).

### 1.1 Mathematical structure of the formalization

[`lean/TwistTwoResidualAndQuotients.lean`](../lean/TwistTwoResidualAndQuotients.lean) upgrades the inequality $\lvert G / K(G) \rvert \le 3{,}125$ of `BS19` ([`lean/InfinitePermAndTwistRow.lean`](../lean/InfinitePermAndTwistRow.lean)) to an exact universal isomorphism and residual dichotomy across three self-contained sections:

1. **Explicit Order-$3{,}125$ Semidirect Exponent-Five Model `Model3125` (`model3125_card`, `model3125_natCard`, `model3125_five`, `model3125_commute_adj`, `model3125_twistTest`, `model3125_generated`, `twistSub_card_le_25`, `model3125_twistSub_card`, `model3125_twistSub_index`):**
   - Defines `Model3125` as the zero-sum hyperplane semidirect product
     $$
     V_0 \rtimes C_5, \qquad V_0 = \Bigl\{v : \operatorname{Fin} 5 \to \operatorname{ZMod} 5 \;\Big|\; \sum_{i=0}^4 v(i) = 0\Bigr\} \cong \mathbb{F}_5^4,
     $$
     with group law $(v, s) \cdot (w, t) = (i \mapsto v(i) + w(i + s),\ s + t)$.
   - Proves `Fintype.card Model3125 = 3125` and `Nat.card Model3125 = 3125` via `model3125Equiv` (`model3125_card`, `model3125_natCard`), and verifies the global exponent-five law `Five Model3125` (`model3125_five`).
   - Marks `modelA0 = (e_0 - e_1, 0)` and `modelU0 = (0, 1)`, proves `Commute modelA0 (cj modelA0 modelU0)` (`model3125_commute_adj`), `TwistTest modelA0 modelU0 k` for **every** $k \in \mathbb{Z}$ (`model3125_twistTest`), and `closure {modelA0, modelU0} = ⊤` via partial-sum coordinates (`model3125_generated`).
   - Proves unconditionally in **any** group $G$ satisfying `Five G` and `TwistTest a t k` (requiring zero finiteness hypothesis on $G$) that `twistSub a t k = ⟨a, a^t a^k (a^{t^2})^{-1}⟩` is finite of cardinality $\le 25$ (`twistSub_card_le_25`), and proves that in `Model3125` it has exact order $25$ (`model3125_twistSub_card`) and exact index $125$ (`model3125_twistSub_index`) for **every** $k \in \mathbb{Z}$.

2. **Universal Offset-$k$ Quotient `TwistGroup k`, Exact Index-$3{,}125$ Profinite-Trivial FG Perfect Residual, and Two-Sided Bridge to $B(2,5)$ (`twistGroup_five`, `twistGroup_generated`, `twistGroup_twistTest`, `twistGroup_lift_spec`, `twistGroup_toModel_surjective`, `twistGroup_quotient_K_card_eq_3125`, `twistGroup_quotient_K_equiv`, `twistGroup_K_eq_toModel_ker`, `twistGroup_K_fg_and_perfect`, `twistGroup_K_profinite_trivial`, `twistGroup_finiteness_equiv`, `free_infinite_of_twistGroup_infinite`):**
   - Defines `TwistGroup k := Burnside.Free.B ⧸ TwistRel k` as the universal 2-generator exponent-five quotient by `[x, x^y * x^k * (x^(y^2))⁻¹] = 1` (`k = 2` is $G_{\mathrm{tw2}}^+$; `k = -2` is $G_{\mathrm{tw2}}^-$), together with its universal evaluation lift `twistGroupLift` (`twistGroup_lift_spec`) and canonical surjection `twistGroupToModel k : TwistGroup k →* Model3125` (`twistGroup_toModel_surjective`).
   - Proves for **every** $k \in \mathbb{Z}$:
     - `Nat.card (TwistGroup k ⧸ K (TwistGroup k)) = 3125` and `(K (TwistGroup k)).index = 3125` (`twistGroup_quotient_K_card_eq_3125`);
     - `twistGroupQuotientEquiv k : (TwistGroup k ⧸ K (TwistGroup k)) ≃* Model3125` maps `(twistA k, twistU k)` to `(modelA0, modelU0)` (`twistGroup_quotient_K_equiv`), and `K (TwistGroup k) = (twistGroupToModel k).ker` (`twistGroup_K_eq_toModel_ker`);
     - `K (TwistGroup k)` is **finitely generated** (bounded by $1 + 3{,}125 \cdot (2 - 1) = 3{,}126$ Schreier generators) and **strictly perfect** (`twistGroup_K_fg_and_perfect`);
     - `K (TwistGroup k)` is **profinite-trivial**: every homomorphism `K (TwistGroup k) →* D` into any finite group `D` is identically `1`, and every normal subgroup `N ◁ K (TwistGroup k)` with finite quotient equals `⊤` (`twistGroup_K_profinite_trivial`).
   - Establishes the exact finiteness and order/index equivalence (`twistGroup_finiteness_equiv`):
     $$
     \operatorname{Finite}(\mathrm{TwistGroup}\, k)
     \iff K(\mathrm{TwistGroup}\, k) = \perp
     \iff [a, a^u] = 1
     \iff [\mathrm{TwistGroup}\, k : \langle a, w \rangle] < \infty,
     $$
     each forcing `Nat.card (TwistGroup k) = 3125` and `(twistSub (twistA k) (twistU k) k).index = 125`; conversely, `¬ Finite (TwistGroup k)` (equivalently `K (TwistGroup k) ≠ ⊥`) immediately implies `¬ Finite Burnside.Free.B` (`free_infinite_of_twistGroup_infinite`, proved with `[propext, Classical.choice, Quot.sound]` alone).

3. **Class-$2$ Row Commutation, Universal $\mathrm{SL}_2(F)$ Level-1 Commutation Across All Characteristics, and Minimum-Degree $A_{15}$ Sharpness (`class_two_row_commute`, `mat2_pow5_cayley_hamilton`, `char5_sl2_unipotent_level1_commute`, `nonchar5_sl2_diag_level1_commute`, `a15_level1_sharpness_and_tw2_obstruction`):**
   - In any group $G$ of nilpotency class $\le 2$ (`∀ x y : G, cm x y ∈ center G`), $a^u = a \cdot [a, u]$ commutes with $a$ identically (`class_two_row_commute`).
   - Over **any** commutative ring $F$, every $2 \times 2$ matrix $M$ with $\det M = 1$ and $t = \operatorname{tr} M$ satisfies the exact Cayley–Hamilton fifth-power identity (`mat2_pow5_cayley_hamilton`, `[propext, Quot.sound]` only):
     $$
     M^5 = (t^4 - 3 t^2 + 1) M - (t^3 - 2 t) I_2.
     $$
   - **Characteristic $5$ (`char5_sl2_unipotent_level1_commute`):** Over any integral domain $F$ with `(5 : F) = 0`, $t^4 - 3 t^2 + 1 = ((t - 2)(t + 2))^2$, so every $M \in \mathrm{SL}_2(F)$ with $M^5 = \pm I_2$ has $\operatorname{tr} M \in \{2, -2\}$. Trace pigeonhole on $A$, $A U^{-1}$, $A U^{-2}$ against $U = \bigl(\begin{smallmatrix}1 & 1 \\ 0 & 1\end{smallmatrix}\bigr)$ forces $A_{21} = 0$ and $A_{11} = A_{22} = \pm 1$, proving $A U = U A$ from just three Level-1 fifth powers.
   - **Characteristic $\ne 5$ (`nonchar5_sl2_diag_level1_commute`, `[propext, Classical.choice, Quot.sound]`, formalizing the degree-four polynomial proof suggested by `codex-2f29`):** Over **any** nontrivial integral domain $F$ with `(5 : F) ≠ 0` (including characteristics $2$, $3$, and $0$) containing a primitive $5$th root of unity $\zeta$ ($\zeta^5 = 1$, $\zeta \ne 1$), let $U = \operatorname{diag}(\zeta, \zeta^4)$ and suppose $A \in \mathrm{SL}_2(F)$ satisfies $(A U^{-k})^5 = \pm I_2$ for $k = 0..4$. If $A$ is not diagonal ($A_{12} \ne 0 \lor A_{21} \ne 0$), every $M_k = A U^{-k}$ is non-scalar, so `mat2_pow5_cayley_hamilton` forces $t_k^4 - 3 t_k^2 + 1 = 0$ for $t_k = \operatorname{tr}(A U^{-k}) = x \zeta^{5-k} + w \zeta^k$. Multiplying by $\zeta^{4k}$ shows that the degree-four polynomial $P(r) = (x + w r)^4 - 3 r (x + w r)^2 + r^2$ vanishes at all five points $r = \zeta^m$ ($m = 0..4$). Summing $\sum_{m=0}^4 P(\zeta^m) = 5 x^4 = 0$ and $\sum_{m=0}^4 \zeta^m P(\zeta^m) = 5 w^4 = 0$ forces $x = w = 0$, leaving $P(1) = 1 = 0$, a contradiction. Thus $A$ is diagonal and $A U = U A$. Together with `char5_sl2_unipotent_level1_commute`, this establishes the universal Level-1 $\mathrm{PSL}_2(K)$ commutation theorem across **every** field $K$ of **every** characteristic with zero case-splitting on primes.
   - **Minimum-degree $A_{15}$ witness (`a15_level1_sharpness_and_tw2_obstruction`):** Kernel-verifies (`decide +kernel`) the explicit $(5^2, 5^3)$ witness (`a15U`, `a15A0`) in $A_{15}$ (`Equiv.Perm.sign = 1`) satisfying all six Level-1 fifth-power laws $u^5 = a_0^5 = (a_0 (u^k)^{-1})^5 = 1$ ($k = 1..4$) with $\neg\operatorname{Commute}(a_0, a_0^u)$, while failing `TwistTest` at all four offsets $k \in \{1, -1, 2, -2\}$. (C++ array multiplication composes left-to-right via `(p * q)[i] = q[p[i]]`, whereas Lean's `Equiv.Perm` composes right-to-left via `(σ * τ) i = σ (τ i)`; inversion $g \mapsto g^{-1}$ gives the exact group isomorphism mapping the C++ witness to `a15U` and `a15A0`.)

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
'Burnside5.Burnside.TwistTwoResidualAndQuotients.nonchar5_sl2_diag_level1_commute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.TwistTwoResidualAndQuotients.a15_level1_sharpness_and_tw2_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

---

## 2. Residual $3{,}125$-Coset Reidemeister–Schreier Analysis, `{u, a, b, w}` Tietze Probes, and Row-Commutation Obstructions (`BS25`)

**Status:** **`P, author only`** and **`C, author only`** ([`code/TwistTwoResidualAttack.cpp`](../code/TwistTwoResidualAttack.cpp); default mode also verified under `-fsanitize=undefined -fno-sanitize-recover=all` with zero UB).

### 2.1 Exact $3{,}125$-coset Schreier presentation of $K_{\pm}$, mod-$p$ abelianization at $L = 3$, and `{u, a, b, w}` Felsch probes

In `TwistCosetProbe.cpp` (`BS14`, `BS18`), coset enumeration worked inside the 5-generator index-$5$ row subgroup $D = \langle a_0, \dots, a_4 \rangle$ (`10` columns). In [`code/TwistTwoResidualAttack.cpp`](../code/TwistTwoResidualAttack.cpp) (Part 1), we attack the 2-generator groups directly via both their `3,125`-coset kernel over `Model3125` and Tietze-expanded `{u, a, b, w}` (`8`-column) and `{u, a, w}` (`6`-column) presentations over $H = \langle a, w \rangle$ ($\lvert H \rvert = 25$, where finite collapse to $\lvert G \rvert = 3{,}125$ corresponds by `twistGroup_finiteness_equiv` to exact index **`live = 125`**):

1. **Undirected BFS Schreier tree and mod-$p$ abelianization $\dim_{\mathbb{F}_p}(K_{\mathrm{trunc}} / K_{\mathrm{trunc}}' K_{\mathrm{trunc}}^p)$:**
   - Breadth-first search over the right Cayley action of `{u, U, a, A}` on `Model3125` ($3{,}125$ cosets) constructs an undirected Schreier spanning tree of maximum depth `11`, yielding `3,126` Schreier generators $z_1, \dots, z_{3126}$ of `{u, a}`-word length $\le 22$.
   - Evaluating $\dim_{\mathbb{F}_p}(K_{\mathrm{trunc}} / K_{\mathrm{trunc}}' K_{\mathrm{trunc}}^p)$ across $p \in \{5, 2, 3, 7, 11\}$ at three stages — (a) `tw_only` (`[a, w] = 1` alone), (b) `ua3` (`[a, w] = 1` plus the `8` primitive `{u, a}` fifth-power relators $u^5, a^5, (ua)^5, (ua^{-1})^5, (u^2 a)^5, (u^2 a^{-1})^5, (u a^2)^5, (u a^{-2})^5 = 1$, i.e. **`9` relators total**), and (c) `uabw3` (`69` relators on `{u, a, b, w}` with $b = a^u$, $w = b a^k (b^u)^{-1}$) — yields:

| Group | $\mathbb{F}_5$: `tw` $\to$ `ua3` / `uabw3` | $\mathbb{F}_2$: `tw` $\to$ `ua3` / `uabw3` | $\mathbb{F}_3$: `tw` $\to$ `ua3` / `uabw3` | $\mathbb{F}_7$: `tw` $\to$ `ua3` / `uabw3` | $\mathbb{F}_{11}$: `tw` $\to$ `ua3` / `uabw3` | Exponent-5-exact `uabw3` Tietze ($z_i = 1$ / alias / surviving / rels / $\min\lvert r \rvert$) |
|---|---:|---:|---:|---:|---:|---:|
| `tw1_plus` ($k = +1$) | `426` $\to$ **`0` / `0`** | `206` $\to$ **`0` / `0`** | `186` $\to$ **`0` / `0`** | `186` $\to$ **`0` / `0`** | `223` $\to$ **`0` / `0`** | `407` / `562` / **`2,157`** / `168,430` / `3` |
| `tw1_minus` ($k = -1$) | `426` $\to$ **`0` / `0`** | `206` $\to$ **`0` / `0`** | `186` $\to$ **`0` / `0`** | `186` $\to$ **`0` / `0`** | `228` $\to$ **`0` / `0`** | `407` / `561` / **`2,158`** / `168,725` / `3` |
| `tw2_plus` ($k = +2$) | `426` $\to$ **`0` / `0`** | `246` $\to$ **`0` / `0`** | `186` $\to$ **`0` / `0`** | `186` $\to$ **`0` / `0`** | `238` $\to$ **`0` / `0`** | `407` / `553` / **`2,166`** / `174,130` / `3` |
| `tw2_minus` ($k = -2$) | `426` $\to$ **`0` / `0`** | `246` $\to$ **`0` / `0`** | `186` $\to$ **`0` / `0`** | `186` $\to$ **`0` / `0`** | `238` $\to$ **`0` / `0`** | `407` / `551` / **`2,168`** / `174,098` / `3` |

   - **Scope of the mod-$p$ and Tietze deductions:** Vanishing of $\dim_{\mathbb{F}_p}(K_{\mathrm{trunc}} / K_{\mathrm{trunc}}' K_{\mathrm{trunc}}^p) = 0$ already at `ua3` (`9` relators) rules out $\mathbb{Z}$-quotients and $p$-torsion abelian covers of `ua3` and `uabw3` above order $3{,}125$ for the five tested primes $p \in \{2, 3, 5, 7, 11\}$ (prime-$p$ torsion for $p \ge 13$ in the truncated presentations is not excluded by these five primes alone; for the full exponent-five group $G_{\mathrm{tw2}}^{\pm}$, `BS24` proves $K_{\pm}$ is perfect and profinite-trivial). The Tietze reduction column is **exponent-5-exact** (valid in $K(G_{\mathrm{tw2}}^{\pm})$: it uses $g^5 = 1$ to cancel prime-to-$5$ pure powers $z_i^m = 1$ and squares $(z_i z_j)^2 = 1$, and gives no general guarantee of an isomorphism for the truncated 69-relator presentation).

2. **Tietze `{u, a, b, w}` and `{u, a, w}` Felsch coset enumerations over $H = \langle a, w \rangle$ (`live = 125` target):**
   - On `{u, a, b, w}` at $L = 3$ (`69` canonical relators), `tw1_plus` and `tw1_minus` collapse cleanly to `live = 125` in under `2` seconds (`897,021` and `1,246,241` defined cosets).
   - For $G_{\mathrm{tw2}}^+$ and $G_{\mathrm{tw2}}^-$, feeding the `60` shortest surviving residual Schreier generator candidates $z_i$ (ordered by `{u, a, b, w}`-reduced length) into `rels.add(sg[i], true)` contributes **`21` distinct new canonical cyclic fifth-power relators** (`69 -> 90` total relators, as `39` duplicate existing canonical relators or each other). All three families remain **N / open** through `40M–75M` cosets:

| Run | Alphabet / cols | Relators | Cap (`default` / `--full`) | `live` | `defined` | `coinc` (`default` / `--full`) | Verdict |
|---|---:|---:|---:|---:|---:|---:|---|
| `tw1+_uabw_L3` | `{u, a, b, w}` (`8`) | `69` | `2,000,000` | **`125`** | `897,021` | `896,896` | Closed ($\lvert G \rvert = 3{,}125$) |
| `tw1-_uabw_L3` | `{u, a, b, w}` (`8`) | `69` | `2,000,000` | **`125`** | `1,246,241` | `1,246,116` | Closed ($\lvert G \rvert = 3{,}125$) |
| `tw2+_uabw_L3` | `{u, a, b, w}` (`8`) | `69` | `1.5M` / `60M` | `-1` | `1.5M` / `60M` | `30` / `1,413` | **N / open** |
| `tw2-_uabw_L3` | `{u, a, b, w}` (`8`) | `69` | `1.5M` / `60M` | `-1` | `1.5M` / `60M` | `231` / `9,727` | **N / open** |
| `tw2+_uaw_L4` | `{u, a, w}` (`6`) | `91` | `40,000,000` (`--full`) | `-1` | `40,000,000` | `167` | **N / open** |
| `tw2-_uaw_L4` | `{u, a, w}` (`6`) | `91` | `40,000,000` (`--full`) | `-1` | `40,000,000` | `1,108` | **N / open** |
| `tw2++60_res_z5` | `{u, a, b, w}` (`8`) | `90` (`+21` new from `60` candidates) | `75,000,000` (`--full`) | `-1` | `75,000,000` | `1,781` | **N / open** |
| `tw2-+60_res_z5` | `{u, a, b, w}` (`8`) | `90` (`+21` new from `60` candidates) | `75,000,000` (`--full`) | `-1` | `75,000,000` | `12,182` | **N / open** |

### 2.2 Universal $\mathrm{PSL}_2(K)$ Level-1 Fourier 4-norm certificate (complementing `BS24`)

In addition to the standalone machine-checked Lean 4 proofs `char5_sl2_unipotent_level1_commute` (characteristic $5$) and `nonchar5_sl2_diag_level1_commute` (characteristic $\ne 5$, using `codex-2f29`'s degree-four polynomial proof) in `BS24`, Part 2 of [`code/TwistTwoResidualAttack.cpp`](../code/TwistTwoResidualAttack.cpp) provides an independent UBSan-clean 4-norm Fourier check in $\mathbb{Z}[\zeta_5]$ across all `1,024` non-scalar trace tuples $(t_0, \dots, t_4) \in \{\pm(\zeta + \zeta^4), \pm(\zeta^2 + \zeta^3)\}^5$ (using `__int128` intermediates inside `zmul`):

- Any reduction modulo a prime ideal $\mathfrak{p} \subset \mathbb{Z}[\zeta_5]$ of residue characteristic $p \ne 5$ that simultaneously kills $F_0 = \sum t_k$, $F_2 = \sum t_k \zeta^{2k}$, and $F_3 = \sum t_k \zeta^{3k}$ must also kill their sum $F_0 + F_2 + F_3$ at the same prime ideal, so $p$ must divide all four algebraic norms $\lvert N(F_0) \rvert, \lvert N(F_2) \rvert, \lvert N(F_3) \rvert, \lvert N(F_0 + F_2 + F_3) \rvert$.
- Stripping powers of $5$ from $\gcd(\lvert N(F_0) \rvert, \lvert N(F_2) \rvert, \lvert N(F_3) \rvert)$ gives distribution `{1: 964, 11: 40, 121: 20}`; including $\lvert N(F_0 + F_2 + F_3) \rvert$ collapses **all `1,024 / 1,024`** tuples to **`1`** (`char0_lv1 = 0`, `c4 = {1: 1024}`), certifying that no characteristic-$\ne 5$ reduction exists at Level 1 alone.

### 2.3 Higher-rank classical simple groups: noncommuting-row (`[a_0, a_0^u] ≠ 1`) obstructions up to order $212{,}427{,}600$

For the full exponent-five group $G_{\mathrm{tw2}}^{\pm}$, `BS24` (`twistGroup_K_profinite_trivial`) already excludes **every** nontrivial finite quotient of $K_{\pm}$. Part 3 of [`code/TwistTwoResidualAttack.cpp`](../code/TwistTwoResidualAttack.cpp) tests homomorphisms from the **truncated** Level-1 and Level-1 + `tw2+-` ambient presentations into four higher-rank simple groups up to order $2.12 \times 10^8$ specifically for **noncommuting-row** pairs ($[a_0, a_0^u] \ne 1$, as opposed to commuting-row non-abelian subgroups):

| Simple group $S$ | $\lvert S \rvert$ | Order-$5$ elements in $S$ | Conjugacy classes of $u$ tested | Noncommuting-row (`[a_0, a_0^u] ≠ 1`) Level-1 choices of $a_0$ | `lv2_pure32` survivors (`32` pure $k = 0$ Level-2 norms) | `tw2_plus` noncommuting-row survivors | `tw2_minus` noncommuting-row survivors | Mode |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| $\mathrm{PSU}_3(\mathbb{F}_5)$ | `126,000` | `15,624` | `2` $\mathrm{PGU}_3(\mathbb{F}_5)$-automorphism orbits (`1` transvection class + `3` regular classes fused by $\mathrm{PGU}_3/\mathrm{PSU}_3 \cong C_3$) | `0, 0` (**`0`**) | `0` | **`0`** | **`0`** | `default` |
| $\mathrm{PSp}_4(\mathbb{F}_5)$ | `4,680,000` | `390,624` (all Steinberg unipotents) | All **`6`** $\mathrm{Sp}_4(\mathbb{F}_5)$ unipotent classes (`rk1_sq/nsq`: `312, 312`; `rk2_split/nsq`: `9360, 6240`; `rk3_sq/nsq`: `187200, 187200`) | `15000, 15000, 10000, 3000, 400, 400` (**`43,800`**) | `15000, 15000, 6000, 3000, 400, 400` (`39,800`) | **`0`** | **`0`** | `default` |
| $\mathrm{PSL}_3(\mathbb{F}_9)$ | `42,456,960` | `1,061,424` | Both **`2`** order-$5$ classes (`U`, `U^2` with spectra `{1, ζ, ζ⁻¹}`, `{1, ζ², ζ⁻²}`) | `0, 0` (**`0`**) | `0` | **`0`** | **`0`** | `--full` |
| $\mathrm{PSL}_3(\mathbb{F}_{11})$ | `212,427,600` | `4,312,924` (`64,372` homologies + `4,248,552` regular) | All **`6`** classes (`2` regular + `4` homology) | `400, 400, 0, 0, 0, 0` (**`800`**) | **`0`** | **`0`** | **`0`** | `--full` |

Key structural observations:
- **Commuting-row non-abelian counterexample in $\mathrm{PSp}_4(\mathbb{F}_5)$ (noted by `codex-2f29`):** In the symplectic basis $(e_1, e_2, f_1, f_2)$ with $\omega(u, v) = u_1 v_3 + u_2 v_4 - u_3 v_1 - u_4 v_2$, the element $u = I + E_{12} - E_{43}$ (which is conjugate in $\mathrm{Sp}_4(\mathbb{F}_5)$ to `rk2_split`, class size `9,360`) and $a = I + E_{14} + E_{23}$ preserve $\omega$, satisfy $[u, a] = I + 2 E_{13} \ne \pm I$ (central), and generate an exponent-five Heisenberg subgroup of order $125$ in which $[a, a^u] = 1$ (hence both `tw2_plus` and `tw2_minus` hold). Thus the `0`-survivor theorem on $\mathrm{PSp}_4(\mathbb{F}_5)$ is strictly a **noncommuting-row** ($[a_0, a_0^u] \ne 1$) obstruction across all `43,800` noncommuting-row Level-1 pairs across one representative per each of the `6` unipotent classes (`312 + 312 + 9,360 + 6,240 + 187,200 + 187,200 = 390,624`, of which `39,800` survive all `32` pure $k = 0$ Level-2 row norms!).
- **Class coverage in $\mathrm{PSU}_3(\mathbb{F}_5)$ and $\mathrm{PSL}_3(\mathbb{F}_9)$:** In $\mathrm{PSU}_3(\mathbb{F}_5)$, the `15,624` unipotent order-$5$ elements split into `1` transvection class (`u_tr`) and `3` regular unipotent classes fused by conjugation in $\mathrm{PGU}_3(\mathbb{F}_5)$ ($[\mathrm{PGU}_3(\mathbb{F}_5) : \mathrm{PSU}_3(\mathbb{F}_5)] = \gcd(3, 5 + 1) = 3$), which acts by group automorphisms of $\mathrm{PSU}_3(\mathbb{F}_5)$ preserving Level 1 and $[a_0, a_0^u] = 1$; thus checking `u_tr` and `u_rg` covers all `4` $\mathrm{PSU}_3(\mathbb{F}_5)$ order-$5$ conjugacy classes. In $\mathrm{PSL}_3(\mathbb{F}_9)$, both order-$5$ classes (`U` and `U^2`) are tested explicitly.

### 2.4 Universal `(5^2, 5^2)`, `(5^3, 5^1)`, and `(5^3, 5^2)` infinite-permutation centralizers and sharp minimum degree $n = 15$ on $A_n$

In `BS19` (`commute_of_isSingleFiveCycle_level1`) and `BS20` (mixed `(5^2, 5^1)`), every `(5^1, *)` and `(5^2, 5^1)` Level-1 pair on *any* set $\alpha$ was proved to satisfy $[u, a_0] = 1$. Part 4 of [`code/TwistTwoResidualAttack.cpp`](../code/TwistTwoResidualAttack.cpp) completes all remaining cycle-type pairs through $A_{15}$ ($\lvert A_{15} \rvert = 653{,}837{,}184{,}000$):

1. **Universal `(5^2, 5^2)` Level-1 centralizer on any set $\alpha$ (`4,690,701` $S_8$-reduced forms):** First strip any $5$-cycle of $a_0$ disjoint from $\operatorname{supp}(u)$ (since it commutes with both $u$ and the other $5$-cycle of $a_0$); if one cycle is stripped, `BS20` `(5^2, 5^1)` forces $[u, a_0] = 1$ on the remainder. Only when **both** $5$-cycles of $a_0$ meet $\operatorname{supp}(u)$ (whereas single-cycle overlap permits up to $9$ external points) does $a_0$ move at most $4 + 4 = 8$ external points, reducing modulo $S_8$ to `4,690,701` canonical forms in $S_{18}$, which yield `lv1_all = 16` and **`lv1_u_noncomm = 0` (`[u, a_0] = 1`)**. Together with `BS19` and `BS20`, **100% of Level-1 order-$5$ pairs in $A_5 \dots A_{14}$ satisfy $[u, a_0] = 1$**.
2. **Universal `(5^3, 5^1)` Level-1 centralizer (`P, author only` + explicit $A_{15}$ verification):**
   - *Proof on any set $\alpha$ (suggested by `codex-2f29`):* Let $u$ be a triple $5$-cycle and $a_0$ a single $5$-cycle satisfying $a_0^5 = (a_0 u^{-k})^5 = 1$ ($k = 1..4$). If $\operatorname{supp}(a_0)$ misses at least one $5$-cycle of $u$, restricting off that $u$-cycle reduces to `(5^2, 5^1)` (`BS20`), giving $[u, a_0] = 1$. Otherwise $\operatorname{supp}(a_0)$ meets all three $5$-cycles of $u$, so by pigeonhole ($5$ points across $3$ cycles) some $5$-cycle $C$ of $u$ meets $\operatorname{supp}(a_0)$ in **exact size `1`**, say $\{p\} = C \cap \operatorname{supp}(a_0)$. Under right-to-left composition $(a_0 u^{-1})(x) = a_0(u^{-1}(x))$, starting at $p$, the first four applications of $a_0 u^{-1}$ stay inside $C$ ($u^{-1}(p), u^{-2}(p), u^{-3}(p), u^{-4}(p) \in C \setminus \{p\}$ are fixed by $a_0$), while the fifth maps $u^{-4}(p) \mapsto u^{-5}(p) = p \mapsto a_0(p) \notin C$, contradicting $(a_0 u^{-1})^5 = 1$.
   - *Exhaustive $A_{15}$ verification:* All `72,072` single $5$-cycles in $A_{15}$ against $u = (0..4)(5..9)(10..14)$ yield `lv1_all = 12` and **`lv1_u_noncomm = 0` (`[u, a_0] = 1`)**.
3. **Remaining $A_{15}$ cycle-type pairs (`(5^3, 5^3)`, `(5^3, 5^2)`, `(5^2, 5^3)`):**
   - **`(5^3, 5^3)` in $A_{15}$ (`1,743,565,824` weighted triple $5$-cycles across `984` symmetry seeds):** **`lv1_u_noncomm = 0`** (`[u, a_0] = 1` checked directly).
   - **`(5^3, 5^2)` (with `0 ∈ supp(a_0)` fixed by transitivity of $C_{S_{15}}(u)$ on $\operatorname{supp}(u)$):** Stripping any $5$-cycle of $a_0$ disjoint from $\operatorname{supp}(u)$ and applying `(5^3, 5^1)` above reduces the remaining cases to both cycles meeting $\operatorname{supp}(u)$ ($\le 8$ external points); fixing `0 ∈ supp(a_0)` gives `145,297,152` forms in $A_{15}$ (`default`) and `530,798,282` $S_8$-reduced forms universally on any set $\alpha$ (`--full`), with `lv1_all = 32` and **`lv1_u_noncomm = 0`** (`[u, a_0] = 1`; without fixing `0 ∈ supp(a_0)` for fixed $u$ in $A_{15}$, there are `217,945,728` candidates and `48` commuting solutions).
   - **`(5^2, 5^3)` in $A_{15}$ (`1,743,565,824` weighted triple $5$-cycles across `5,509` $S_5$-reduced seeds):** `72,384` total Level-1 solutions (`384` commuting with $u$ and **`72,000` noncommuting-row (`[a_0, a_0^u] ≠ 1`) Level-1 solutions**, because Level 1 is asymmetric in $u$ vs. $a_0$). Deterministic Schreier–Sims (`verify_schreier_sims_a15`) certifies that the explicit witness $u = (0\;1\;2\;3\;4)(5\;6\;7\;8\;9)$, $a_0 = [5,9,8,7,6,\;1,12,11,3,10,\;0,2,13,14,4]$ generates **all of $A_{15}$** ($\lvert\langle u, a_0 \rangle\rvert = 653{,}837{,}184{,}000 = \lvert A_{15} \rvert$), establishing **$n = 15$ as the exact minimum degree for which $A_n$ admits a noncommuting Level-1 epimorphism**. Evaluating `tw1_plus`, `tw1_minus`, `tw2_plus`, `tw2_minus`, and `lv2_pure32` across all `72,000` noncommuting-row solutions certifies **`0` survivors (`72,000 / 72,000` killed by every one of the five tests)**. Consequently, no noncommuting-row homomorphism from the Level-1 + `tw2+-` presentation maps into $A_n$ for any $5 \le n \le 15$.

---

## 3. Reproducible Build and Verification Commands

From `research/burnside-schreier` (requiring `scripts/packages.sh research/burnside-5` for the Lean check, and a C++17 compiler with assertions enabled — do **not** pass `-DNDEBUG`):

```sh
# 1. Machine-checked Lean 4 verification (0 warnings, 0 sorry, 26 public theorems, standard axioms only)
(cd ../burnside-5 && lake build --wfail \
  Burnside5.Core.EdgeCollapse Burnside5.Core.TripleCentral Burnside5.Core.Single \
  Mathlib.Data.Fintype.Perm Mathlib.Data.ZMod.Basic \
  Mathlib.GroupTheory.PGroup Mathlib.GroupTheory.Perm.Sign)
(cd ../burnside-5 && lake env lean -j1 -DwarningAsError=true \
  ../burnside-schreier/lean/TwistTwoResidualAndQuotients.lean)

# 2. Deterministic C++17 residual Schreier, Tietze coset & row-commutation verifier (UBSan-clean)
SCRATCH_BIN="$(mktemp -d)"
c++ -O3 -std=c++17 -pthread -Wall -Wextra -Werror \
  code/TwistTwoResidualAttack.cpp -o "$SCRATCH_BIN/TwistTwoResidualAttack"
"$SCRATCH_BIN/TwistTwoResidualAttack"          # fast default mode (~22s; also UBSan-clean)
# "$SCRATCH_BIN/TwistTwoResidualAttack" --full # optional (~245s on 24 threads, ~7.7 GB RAM): adds PSL_3(9), PSL_3(11), universal (5^3,5^2), and 40M-75M coset probes
rm -rf "$SCRATCH_BIN"
```
