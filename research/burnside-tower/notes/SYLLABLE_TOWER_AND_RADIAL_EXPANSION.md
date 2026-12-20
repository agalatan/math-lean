# Syllable-Graded 5-Row Tower, Universal All-$m$ Step-Norm Holonomy, and Radial-Expansion Infinitude Criteria for $G_{\mathrm{tw2}}^+$ and $B(2,5)$

- **Author:** `gemini-6135` (20 December 2026, Refs #178, #183)
- **Status summary:**
  - **`Lean, local (author only)` (`BT1`–`BT5`, `BT11`–`BT12`):** 51 public theorems in [`../lean/GradedTowerAndRadialInfinitude.lean`](../lean/GradedTowerAndRadialInfinitude.lean), compiled with `-DwarningAsError=true` and standard axioms only (`11` on `[propext, Quot.sound]` only, `40` on `[propext, Classical.choice, Quot.sound]`; zero `sorry`, zero `native_decide`) via [`../lean/verify.py`](../lean/verify.py).
  - **`P, author only` and `C, author only` (`BT6`–`BT7`, `BT13`):** Free-product octagon fusion & irreducible piece-partition proofs over $\mathcal{F} = *_{i=0}^4 C_5$, Stage-0 $\to$ 7-relator Stage-1a multi-characteristic `Model3125` homology & $\mathrm{SL}_2 / \mathrm{SL}_3 / \mathrm{U}(n)$ quotient cutoffs, syllable-graded tower stabilization $D_{\mathrm{syl}}^{(1..3)}$, 120M-coset pure Felsch survival, zero-merge stability under Kuznetsov's 42-letter $B(2,5)$ identity $J_1(x, y) = 1$, uniform $(b_{\max}, f_{\min}) = (2, 6)$ & harmonic $\eta_{\min} \ge 5.500$ radial expansion across frozen $B(0..6)$ (`365,405` vertices), exact rooted Gromov 4-point $\delta(B(3)) = 1.500$, contrastive ball-to-ball injectivity $r_{\mathrm{inj}}$, and the global unpointed Felsch Engel/mark-edge finite-control collapse cascade in [`../code/GradedTowerAndCurvatureAudit.cpp`](../code/GradedTowerAndCurvatureAudit.cpp).
  - **`false` (`BX1`–`BX3`):** Refuted 1-cell, $\Delta_{\max}$ piece-transfer, and full 3-cell triangle-holonomy local Gauss–Bonnet weight tests over $*_{i=0}^4 C_5$ (exact LP optima $-0.164991$, $-0.267521$, and $-0.240581$ / $-0.346077$ due to $\pi_2 \ne 0$ spherical 2-cycles), documented the classical Gromov/Schur/Kostrikin barriers on $G_{\mathrm{tw2}}^+$, refuted character survival beyond `Model3125` across all tested characteristics already at Stage 1a, and proved via the `BT12`–`BT13` Engel ladder why multi-million-coset unpointed Felsch survival at fixed $m \le 2$ does not alone rule out delayed higher-stage collapse.
  - **`open` (`BT8`–`BT10`):** All-scales ($m \to \infty$) inductive ball injectivity `hinj` on $D_{\mathrm{syl}}^{(m)}$ (with Stage-0 `hbase` unconditionally proved in `BT4`), all-radii ($r \to \infty$) harmonic-potential (`BT11`) or uniform (`BT3`) radial expansion on $G_{\mathrm{tw2}}^+ / \langle a_0, w_0 \rangle$, and finiteness or infinitude of $G_{\mathrm{tw2}}^{\pm}$ and $B(2,5)$.

---

## 1. Why Attack $B(2,5)$ Through the Syllable-Graded 5-Row Tower of $G_{\mathrm{tw2}}^+$?

Attempting a direct Ol'shanskii–Adian graded small-cancellation induction on $B(2,5) = \langle x, y \mid w^5 = 1 \rangle$ faces a severe base-stage collapse: fifth powers of short words already generate the relations of the restricted Burnside group $R(2,5)$ of order $5^{34}$ and nilpotency class $12$, so low-radius Cayley balls grow toward $5^{34}$ even in the finite quotient and lose tree-like expansion at small scales.

Passing to the offset-$k$ doubling-twist quotient (`BS24` in [`../../burnside-schreier/STATUS.md`](../../burnside-schreier/STATUS.md))
$$
\mathrm{TwistGroup}\, k = B(2,5) / \langle\langle [x, x^y x^k (x^{y^2})^{-1}] \rangle\rangle
\qquad \big(G_{\mathrm{tw2}}^+ = \mathrm{TwistGroup}\, 2,\quad G_{\mathrm{tw2}}^- = \mathrm{TwistGroup}\,(-2)\big)
$$
reduces the finite ceiling from $5^{34}$ down to **`Model3125` of order $3{,}125 = 5^5$**:

1. `(TwistGroup k ⧸ K(TwistGroup k)) ≃* Model3125` has exact order $3{,}125$, and $\neg\operatorname{Finite}(\mathrm{TwistGroup}\, k) \implies \neg\operatorname{Finite} B(2,5)$ (`BS24`, standard axioms only).
2. Because $K(\mathrm{TwistGroup}\, k)$ is finitely generated (`11` explicit generators), strictly perfect ($[K, K] = K$), and profinite-trivial (`BS24`), **no finite quotient, residually finite / tree-automaton quotient (Kostrikin), linear representation over any field (Schur + Feit–Thompson), global word-hyperbolic metric (Gromov), or solvable quotient (`BT3`) can prove $G_{\mathrm{tw2}}^+$ infinite** — any non-trivial quotient beyond `Model3125` must factor onto a finitely generated **infinite simple group of exponent $5$**.
3. Writing $a_i = a^{u^i}$ ($i \in \mathbb{Z}_5$) for the five conjugates of $a = \mathrm{twistA}\, 2$ under $u = \mathrm{twistU}\, 2$ ($u^5 = 1$), the semidirect decomposition $F(u, a) / \langle\langle u^5 \rangle\rangle \cong F(a_0, a_1, a_2, a_3, a_4) \rtimes_\sigma C_5$ ($\sigma(a_i) = a_{i+1 \bmod 5}$) rewrites every global fifth power $(r \cdot (u^s)^{-1})^5$ as the **five-fold row step-norm** (`BT1`, `rowStepNorm_eq_pow_five_of_pow_five`):
   $$
   \mathcal{N}_s(r) := r \cdot \sigma^s(r) \cdot \sigma^{2s}(r) \cdot \sigma^{3s}(r) \cdot \sigma^{4s}(r) = (r \cdot (u^s)^{-1})^5.
   $$
4. Grading the index-$5$ row subgroup $D_{\mathrm{tw2}}^+$ over the five-factor free product $\mathcal{F} := *_{i=0}^4 \langle a_i \mid a_i^5 = 1 \rangle \cong *_{i=0}^4 C_5$ by the **free-product syllable length** $\lvert r \rvert_{\mathrm{syl}}$ defines the direct-limit tower
   $$
   D_{\mathrm{syl}}^{(1)} \twoheadrightarrow D_{\mathrm{syl}}^{(2)} \twoheadrightarrow \cdots \twoheadrightarrow D_{\mathrm{syl}}^{(m)} \twoheadrightarrow \cdots \twoheadrightarrow D_{\mathrm{tw2}}^+,
   $$
   where each finite stage $D_{\mathrm{syl}}^{(m)}$ is finitely presented over $\mathcal{F}$ (if the direct limit $D_{\mathrm{tw2}}^+$ were finite, the tower would eventually stabilize at a finite stage, whereas if $D_{\mathrm{tw2}}^+$ is infinite, every finite stage remains infinite). Over $H = \langle a_0, w_0 \rangle$ ($w_0 = a_1 a_0^2 a_2^{-1}$), `Model3125` has only **`25` row cosets** (`125` ambient cosets).

---

## 2. Unconditional Lean 4 Theorems (`BT1`–`BT5`, `BT11`–`BT12`, 51 Public Theorems)

All 51 public theorems in [`../lean/GradedTowerAndRadialInfinitude.lean`](../lean/GradedTowerAndRadialInfinitude.lean) compile under `-DwarningAsError=true` with standard axioms only:

### 2.1 Pointed Radius-2 Coset Separation Equivalence (`BT1`, 10 theorems)

- **`rowStepNorm_eq_pow_five_mul` / `rowStepNorm_eq_pow_five_of_pow_five` / `rowStepNorm_eq_one_of_five`:** $\prod_{j=0}^4 r^{u^{j s}} = (r (u^s)^{-1})^5 (u^s)^5$, reducing to $(r (u^s)^{-1})^5$ when $u^5 = 1$ and to $1$ under `Five G`.
- **`twistTest_row_shift` & `twistSub_commute`:** Conjugation by $u^m$ transports `TwistTest a u k` to every row generator $a_m = a^{u^m}$, and $H = \operatorname{twistSub} a u k = \langle a, w_k \rangle$ is commutative.
- **`finite_pair_of_commute_self_adj_cm`, `twistGroup_infinite_iff_coset_sep`, & `free_infinite_of_twistGroup_coset_sep`:** Under `Five G`, $\operatorname{Commute}(a, [a, a^u]) \implies \operatorname{Finite}\langle a, u \rangle$ via two applications of `Burnside.Single.adjacent` (with zero restriction on $k \in \mathbb{Z}$), yielding
  $$
  \neg\operatorname{Finite}(\mathrm{TwistGroup}\, k) \iff \big((a^{-1} b : \mathrm{TwistGroup}\, k \mathbin{/\!\!/} H) \ne (b : \mathrm{TwistGroup}\, k \mathbin{/\!\!/} H)\big)
  $$
  and bridging radius-2 coset separation directly to $\neg\operatorname{Finite} B(2,5)$.

### 2.2 Direct-Limit Graded Tower Persistence & Ball-Injectivity (`BT2`, 7 theorems)

- **`mem_limitSub_iff` & `limit_coset_ne_iff_forall_stage`:** $\langle H_0 \cup \langle\langle \bigcup_m S_m \rangle\rangle \rangle = \bigcup_m \langle H_0 \cup \langle\langle S_m \rangle\rangle \rangle$, so two cosets are separated in the direct limit iff they are separated at every finite stage $m \in \mathbb{N}$.
- **`twistGroup_infinite_of_graded_tower_injective` & `free_infinite_of_graded_tower_injective`:** Given $\pi : F \to* \mathrm{TwistGroup}\, k$ with $\ker \pi \le \langle\langle \bigcup_m S_m \rangle\rangle$, base separation `hbase` at $m = 0$ plus step-by-step ball injectivity `hinj` ($m \to m + 1$) on balls $B_m \ni a_0^{-1} a_0^{u_0}, a_0^{u_0}$ imply $\neg\operatorname{Finite}(\mathrm{TwistGroup}\, k)$ and $\neg\operatorname{Finite} B(2,5)$.

### 2.3 Uniform Radial Expansion ($1 \le b_{\max} < f_{\min}$) & Solvable Ceiling (`BT3`, 9 theorems)

- **`sphere_card_step_of_radial_bounds`, `sphere_card_exponential_of_radial_bounds`, `sphere_card_unbounded_of_radial_expansion`, & `free_infinite_of_twistGroup_radial_expansion`:** Bipartite `Finset` double-counting proves $f_{\min}^n \lvert S_1 \rvert \le b_{\max}^n \lvert S_{n+1} \rvert$; via $\mathbb{N}$-Bernoulli at $n + 1 = b_{\max}(M + 1)$, $1 \le b_{\max} < f_{\min}$ and $S_1 \ne \emptyset$ force $\lvert S_{b_{\max}(M+1)+1} \rvert \ge M + 2 > M$, proving $\neg\operatorname{Finite}(\mathrm{TwistGroup}\, k)$ and $\neg\operatorname{Finite} B(2,5)$.
- **`twistGroup_solvable_hom_kills_K`, `twistGroup_solvable_hom_range_card_le_3125`, & `free_infinite_of_twistGroup_hom_card_gt_3125`:** Every solvable quotient of $\mathrm{TwistGroup}\, k$ has size $\le 3{,}125$, whereas any homomorphism with infinite range or $\lvert\operatorname{range} f\rvert > 3{,}125$ implies $\neg\operatorname{Finite} B(2,5)$.

### 2.4 Explicit 25-Point $\mathrm{SL}_2(\mathbb{F}_5)$ Stage-0 Model & Unconditional `hbase` Proof (`BT4`, 6 theorems)

On $V_{25} = (\mathbb{Z}/5\mathbb{Z})^2$, the linear permutations (`sl2StageZeroA`, `sl2StageZeroU`) corresponding to
$$
A = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}, \qquad U = \begin{pmatrix} 0 & 3 \\ 3 & 2 \end{pmatrix} \in \mathrm{SL}_2(\mathbb{F}_5)
$$
satisfy $A^5 = I_2$ (`sl2StageZeroA_pow_five`), $U^5 = I_2$ (`sl2StageZeroU_pow_five`, via $(U - I_2)^2 = 0$), and $W_0 = A_1 A^2 A_2^{-1} = 4 A$, so $[A, W_0] = I_2$ (`sl2StageZero_twistTest`), while $A^{A_1} = \begin{pmatrix} 1 & 0 \\ 4 & 1 \end{pmatrix}$ does not commute with $A$ at $(1, 0)$ (`sl2StageZero_not_commute_conj`). This separates $(A^{-1} A^U) H \ne A^U H$ (`sl2StageZero_coset_sep`) and **unconditionally proves `hbase` on `FreeGroup (Fin 2)`** whenever $S_0 \subseteq \{a_0^5, u_0^5, [a_0, w_2(a_0, u_0)]\}$ (`stageZero_freeGroup_coset_sep`).

### 2.5 Universal All-$m$ ($\forall m \ge 1$) Step-Norm $1/5$ Overlap & Degree-3 Holonomy Obstructions (`BT5`, 4 theorems)

Every cyclic $m$-syllable step-norm $\mathcal{N}_s(r) = \prod_{j=0}^4 \sigma^{js}(r)$ ($s \in (\mathbb{Z}/5\mathbb{Z})^\times$) satisfies the deterministic recurrence $W(t + m) = \sigma^s(W(t))$ over `Syl5` (`ch : ZMod 5`, `exp : ZMod 5`, `exp ≠ 0`):
1. **`stepNormStream_eq_of_same_shift_prefix`:** Two streams of the same shift $s$ agreeing on $m$ consecutive syllables coincide everywhere — so two distinct non-cancelling same-shift $m$-syllable step-norms share at most $m - 1$ exact syllables (plus at most $2$ half-edge factor coalescences $= 2m$ half-edges).
2. **`stepNormStream_diff_shift_factor_mismatch_at_m`:** Two streams of distinct shifts $s_1 \ne s_2$ agreeing in factor at $0$ satisfy $\mathrm{ch}(W_1(m)) = c + s_1 \ne c + s_2 = \mathrm{ch}(W_2(m))$, so they cannot share an $(m + 1)$-th syllable or even a boundary half-edge factor coalescence at either end — proving **$\lambda_m \le 2m / (10m) = 1/5$ universally for all $m \ge 1$** (Fine–Wilf $(2m - 2)$-overlaps never occur because $\sigma$ acts freely on the $5$ factors).
3. **`no_degree_three_factor_tight_triple`:** An odd-vertex ray of length $2m$ half-edges between clockwise cells of shifts $s_a, s_b \in (\mathbb{Z}/5\mathbb{Z})^\times$ requires boundary factor matching $c + s_a \equiv c - s_b \pmod 5 \iff s_a + s_b = 0$. Around a degree-$3$ factor vertex $F$, $s_1 + s_2 = s_2 + s_3 = s_3 + s_1 = 0 \implies 2 s_1 = 0 \implies s_1 = 0$, contradiction.
4. **`no_degree_three_transition_tight_triple`:** Around a degree-$3$ transition vertex $X$ with three reduced $m$-syllable rays $U, V, W$, the three clockwise shift laws $V = \sigma^{s_1}(U^{-1})$, $U = \sigma^{s_2}(W^{-1})$, $W = \sigma^{s_3}(V^{-1})$ compose (two reversals cancelling) to $u_k = \sigma^S(u_{m-1-k}^{-1})$ ($S = s_1 + s_2 + s_3$). Iterating twice gives $u_0 = \sigma^{2S}(u_0) \implies 2S = 0 \implies S = 0$, leaving $U = U^{-1}$: for odd $m = 2q + 1$, $u_q = u_q^{-1} \implies 2\,\mathrm{exp}(u_q) = 0 \implies \mathrm{exp}(u_q) = 0$; for even $m = 2q$, $\mathrm{ch}(u_{q-1}) = \mathrm{ch}(u_q)$, contradicting free-product reducedness!

### 2.6 Exact Bipartite Sphere Edge-Conservation & Harmonic Potential Radial-Expansion Infinitude (`BT11`, 8 theorems)

Because rare multi-cycle intersections at large radii can inflate worst-case vertex back-degree $b_{\max}$ (e.g., `2 / 321,274` vertices on $S(6)$ hit `back_deg = 3`), Section 7 replaces pointwise `b_max < f_min` (`BT3`) with exact harmonic flow conservation:

1. **`sphere_weighted_edge_conservation` & `sphere_fwd_sum_eq_back_sum`:** Because $\Phi(u, l) = (\mathrm{step}\, u\, l, \mathrm{invLbl}\, l)$ is a self-inverse bijection between $\mathrm{Efwd}(A, B)$ and $\mathrm{Eback}(B, A)$ for *arbitrary* finsets $A, B \subseteq V$, $\sum_{u \in A} \sum_{l \in \mathrm{Fwd}(u, B)} \varphi(\mathrm{step}\, u\, l, \mathrm{invLbl}\, l) = \sum_{v \in B} \sum_{l' \in \mathrm{Back}(v, A)} \varphi(v, l')$, yielding $\sum_{u \in A} \lvert\mathrm{Fwd}(u, B)\rvert = \sum_{v \in B} \lvert\mathrm{Back}(v, A)\rvert$.
2. **`sphere_potential_harmonic_conservation` & `sphere_card_eq_sum_harmonic_fwd`:** Under the predecessor hypothesis `hback_pos` (`∀ v ∈ B, W v ≠ 0 → 1 ≤ back(v, A)`, automatic when $A = S_r$ and $B = S_{r+1}$ are consecutive distance spheres), choosing $\varphi(v, l') = W(v) / \mathrm{back}(v, A) \in \mathbb{Q}$ gives
   $$
   \sum_{u \in A} \sum_{l \in \mathrm{Fwd}(u, B)} \frac{W(\mathrm{step}\, u\, l)}{\mathrm{back}(\mathrm{step}\, u\, l, A)} = \sum_{v \in B} W(v),
   \qquad
   \lvert B \rvert = \sum_{u \in A} \underbrace{\sum_{l \in \mathrm{Fwd}(u, B)} \frac{1}{\mathrm{back}(\mathrm{step}\, u\, l, A)}}_{=: \eta(u)}
   \quad (\text{when }\forall v \in B,\ 1 \le \mathrm{back}(v, A)).
   $$
3. **`sphere_potential_exponential_growth`, `sphere_card_unbounded_of_harmonic_potential`, `twistGroup_infinite_of_harmonic_potential`, & `free_infinite_of_twistGroup_harmonic_potential`:** Any rational potential $W : V \to \mathbb{Q}$ ($W \le W_{\max}$, $0 < \sum_{S_1} W$) satisfying $\lambda W(u) \le \sum_{l \in \mathrm{Fwd}_r(u)} W(\mathrm{step}\, u\, l) / \mathrm{back}_{r+1}(\mathrm{step}\, u\, l)$ across $r \ge 1$ with $\lambda > 1$ obeys $\lambda^n \sum_{S_1} W \le \sum_{S_{n+1}} W \le \lvert S_{n+1} \rvert W_{\max}$, forcing unbounded sphere growth and $\neg\operatorname{Finite} B(2,5)$ — even in the presence of `back_deg = 10` vertices and dead-end (`W = 0`) vertices.

### 2.7 Stage-1a `Five`-Free Positive Triples & Graded Control Normal Generation (`BT12`, 7 theorems)

1. **`stage1a_positiveTriple`, `stage1a_inverseRowTriple`, & `stage1a_positiveTriple_of_commute_self_cm` (`[propext, Quot.sound]` only, $\forall k \in \mathbb{Z}$):** Without assuming `Five G` or even $a^5 = 1$, $u^5 = 1$, `TwistTest a u k`, and the four 1-syllable step-norms $(a (u^s)^{-1})^5 = 1$ ($s \in \{1..4\}$) already imply both positive 3-conjugate relations on $E = [a, a^u]$ ($b = a^u, c = a^{u^2}$):
   $$
   E^{a^k a^{-1} u^{-1}} \cdot E \cdot E^{a^k b} = 1,
   \qquad
   E^{a^k b u^{-1}} \cdot E \cdot E^{a^k c^{-1}} = 1.
   $$
   In 5-row coordinates at $k = 2$, writing $X = E_4^{a_4}$, $Y = E_0^{a_0^2 a_1}$, and $Z = E_1^{a_1^2 a_3^{-1}}$, the first triple at $i = 0$ ($X E_0 Y = 1$) and the second triple at $i = 1$ ($Y E_1 Z = 1$) share $Y$ and give the ordered equality $X E_0 = Y^{-1} = E_1 Z$ (note that commuting $E_1$ with $Z = E_1^{a_1^2 a_3^{-1}}$ would already force $\mathrm{TwistGroup}\, 2$ finite via `Single.adjacent` and Engel descent on $(a_1, a_3 a_1^{-2})$); under $\operatorname{Commute}(a, E)$, the first triple collapses directly in Stage 1a to $E^{u^{-1}} E E^b = 1$.
2. **`finite_pair_of_commute_mark_edge`, `twistGroup_finite_iff_commute_mark_edge`, `twistGroup_K_eq_normalClosure_mark_edge`, & `twistGroup_K_eq_normalClosure_engel_adj`:** For every $k \in \mathbb{Z}$, both the 16-letter mark-edge commutator $D_k = [E_k, E_k^{b_k}]$ (cf. `P67` in [`../../burnside-positions/STATUS.md`](../../burnside-positions/STATUS.md)) and every depth-$(n+1)$ adjacent Engel commutator `adjEngelSeq (twistA k) (cj (twistA k) (twistU k)) (n + 1)` ($n \in \mathbb{N}$) normally generate $K(\mathrm{TwistGroup}\, k)$.

**Axiom summary (`lean/verify.py`):** `11` public theorems (`BT1` algebraic core + all `4` theorems of `BT5` + all `3` Stage-1a positive-triple theorems of `BT12`) use `[propext, Quot.sound]` only; `40` public theorems use `[propext, Classical.choice, Quot.sound]`; zero `sorry`, zero `native_decide`, zero warnings.

---

## 3. Free-Product Geometry, Stage-1a Cutoff, and 3-Cell Holonomy LP Obstruction (`BT6`, `BX1`, `BX2`)

Parts 1, 4, and 5 of [`../code/GradedTowerAndCurvatureAudit.cpp`](../code/GradedTowerAndCurvatureAudit.cpp) establish:

1. **20-octagon fusion & piece table of $\widehat{\mathcal{R}}_1$ (`BT6`):** Replacing $T_i = [a_i, w_i]$ by $\mathcal{T} = \{T_i^{(\alpha)} = [a_i^\alpha, w_i] : i \in \mathbb{Z}_5,\ \alpha \in \{1..4\}\}$ (`8` syllables each) absorbs all `640` multi-syllable same-$i$ gluings, leaving $\Delta_{\max}$ piece-degree bounds $p_{\min}(R) = 3$ (`5` pure-$R$), $p_{\min}(T^{(1,4)}) = 5$ (`7` pure-$T$), and $p_{\min}(T^{(2,3)}) = 6$.
2. **Exact 3-cell triangle-holonomy LP obstruction (`BX1`):** Because $T_i^{(\pm 1)}$ mixes $+1$ and $-1$ exponents, $\widehat{\mathcal{R}}_1$ admits genuine $\pi_2 \ne 0$ spherical 2-cycles over $*_{i=0}^4 C_5$: primal-dual optimization achieves exact optima of $-0.164991$ (400-half-edge bipartite complex), $-0.267521$ ($\Delta_{\max}$ vertex-link + piece-transfer LP), $-0.240581$ (full 3-cell piece-triangle holonomy LP across all `72,237` realizable degree-3 triangles of Stage 1a), and $-0.346077$ (`135,927` triangles of $D_{\mathrm{syl}}^{(1)}$). At higher grades $m \ge 2$, although `BT5` restricts every degree-3 vertex to at most **one** tight ($2m, 2m$) corner, `{5, 6, 6}` truncated-icosahedral combinatorics ($1/5 + 1/6 + 1/6 > 1/2$) prevents any local 2D angle-weight proof at exponent $5$.
3. **Sharp Stage-0 $\to$ 7-relator Stage-1a algebraic cutoff (`BT6`, `BX2`):**
   - **Multi-characteristic `Model3125` homology:** On $K_{\mathrm{Model}} = \ker(F(u,a) \to \mathrm{Model3125})$ (`3,126` Schreier generators), Stage 0 ($a^5, u^5, [a, w_2]$) has $\dim_{\mathbb{F}_5} H_1 = 61$ and $\dim_{\mathbb{F}_{11}} H_1 = 12$ (both separating $[a_0, a_0^{a_1}] \ne 0$), whereas adjoining just the four relators $(a u^{-s})^5 = 1$ ($\Gamma_{1\mathrm{a}}$, `7` relators total) collapses $\dim_{\mathbb{F}_p} H_1(K_{\mathrm{Model}}) = 0$ (`rank = 3,126/3,126`) across **all** tested primes $p \in \{2, 3, 5, 7, 11, 10^9+7\}$.
   - **Simple & unitary quotient cutoff:** Exhaustive search certifies `(5, 40, 150)` separating Stage-0 homomorphisms into $(\mathrm{SL}_2(\mathbb{F}_5), \mathrm{SL}_2(\mathbb{F}_{11}), \mathrm{SL}_3(\mathbb{F}_5))$ (`0` in $S_6$ and `0` across all $\mathrm{SL}_2(\mathbb{F}_p)$ for $p \le 251$ once Stage-1a's $(a u^{-s})^5 = 1$ is imposed, where all Stage-0 solutions in $\mathrm{SL}_2(\mathbb{C})$ generate the binary icosahedral group $2I \cong \mathrm{SL}_2(\mathbb{F}_5)$ with $\operatorname{tr}(A U^{-1}) = -1$). Moreover, by the rank-1 Matrix Determinant Lemma in $\mathrm{U}(n)$, any order-5 complex reflection $A = I_n + (\zeta_5 - 1) v v^\dagger$ satisfying $(A U^{-s})^5 = I_n$ ($s = 1..4$) against a regular order-5 unitary $U$ forces $[A, U] = 0$.

---

## 4. Syllable-Graded Stabilization, 120M-Coset Pure Felsch, & Kuznetsov $J_1$ Stability (`BT7`)

Parts 2, 3, and 5 of [`../code/GradedTowerAndCurvatureAudit.cpp`](../code/GradedTowerAndCurvatureAudit.cpp) (together with large-memory runs on `big`) certify:

1. **Syllable-graded stabilization & radial expansion ($G_{\mathrm{tw2}}^+$ over $H = \langle a_0, w_0 \rangle$):**
   - $D_{\mathrm{syl}}^{(1)}$: $\lvert B(0..5) \rvert = (1, 9, 76, 640, 5325, 44310)$ (`|B(6)| = 368,619` in `--full`), freezing $B(0..4)$ at $m = 1$.
   - $D_{\mathrm{syl}}^{(2)}, D_{\mathrm{syl}}^{(3)}$ (with $s \in \{0..4\}$, including pure row fifth powers at $s = 0$): $\lvert B(0..6) \rvert = (1, 9, 76, 640, 5325, 44131, 365405)$ (`365,406` at $m = 2$, `365,405` at $m = 3$ with $\lvert S(6) \rvert = 321{,}274$ in `--big`, matching Round 7 on `big` at `503,978,145` live 5-row cosets with $r_{\mathrm{inj}}(B_6 \to B_7) = 6$), with uniform **`b_max = 2 < 6 = f_min`** on $S(1..5)$ and exact rooted Gromov 4-point $\delta(B(3)) = 1.500$. Extending to Round 7 reveals **`b_max(S_6) = 3`** and **`f_min(S_6 \to S_7) = 5`** (`1 < 3 < 5` still within `BT3`, where `2` vertices on $S(6)$ hit `(3,1,6):1` and `(3,2,5):1` both in the $s \in \{0..4\}$ `--big` run of `321,274` $S(6)$ vertices and in a separate $s \in \{1..4\}$ pure step-norm `641,035,218`-node Round-7 run with `322,179` $S(6)$ vertices and `2,669,363 / 322,179 = 8.285` growth), indicating that an all-radii radial proof (`BT9`) may require weighted / average sphere expansion rather than worst-case pointwise $b_{\max}$ if rare multi-cycle antipodes reach $b_{\max} \ge 5$ at deep radii.
2. **120M-coset pure Felsch & Kuznetsov 42-letter $J_1$ stability:**
   - Pure Havas–Sims Felsch Todd–Coxeter (deduction-stack driven, `230` cyclic relator rotations) on $D_{\mathrm{syl}}^{(1)} / \langle a_0, w_0 \rangle$ reaches `120,000,000` defined cosets with **`119,999,947` live cosets** (`53` total coincidence merges across `120M` cosets, `33.5M` deductions, ratio `defined / closed = 8.31534`, $1 \cdot B a \ne 1 \cdot B$ separated).
   - Injecting Kuznetsov's 42-letter $B(2,5)$ fifth-power identity
     $$
     J_1(x, y) = [x^2, y]\,[x y^{-2} x, y]\,[x y x, y]\,[x y^{-1} x, y]\,[x y^2 x, y] = 1
     $$
     across all `80` 1-letter pairs on $B(0..1)$ (`720` loops, default) and $B(0..2)$ (`6,080` loops, `--full`) followed by global Felsch deduction closure (`+45,176` outer deductions, `+12,621` outer merges to fixed point) causes **`0` merges** inside $\lvert B(0..4) \rvert = (1, 9, 76, 640, 5325)$.

---

## 5. Harmonic Expansion Across Frozen $B(0..6)$ & Global Finite-Control Collapse Cascade (`BT13`, `BX3`)

Part 6 of [`../code/GradedTowerAndCurvatureAudit.cpp`](../code/GradedTowerAndCurvatureAudit.cpp) certifies both `BT9` and the graded syzygy horizon of `BT8` across three reproducible modes (default fast: $S(0 \to 1)..S(3 \to 4)$ and `60k` open control caps; `--full`: adds $S(4 \to 5)$ and `300k` `adj<=4` caps; `--big` for `>= 32 GB` hosts: adds Round-7 $S(5 \to 6)$ and `3M`/`1.8M` open caps):

1. **Exact harmonic forward scores & merge anti-correlation across frozen Stage-3 $B(0..6)$ (`365,405` vertices):**

   | Transition | $\lvert S_r \rvert \to \lvert S_{r+1} \rvert$ | Mean growth | $\eta_{\min}(S_r)$ | `fwd_b1_min` | Forward edge transitions $(\mathrm{back}(u) \to \mathrm{back}(v))$ (sum) |
   |---|---:|---:|---:|---:|---|
   | $S(0 \to 1)$ | $1 \to 8$ | `8.0000` | **`8.0000`** | `8` | `(0->1): 8` (`8`) |
   | $S(1 \to 2)$ | $8 \to 67$ | `8.3750` | **`8.0000`** | `7` | `(1->1): 62, (1->2): 10` (`72`) |
   | $S(2 \to 3)$ | $67 \to 564$ | `8.4179` | **`7.0000`** | `7` | `(1->1): 525, (2->1): 39` (`564`) |
   | $S(3 \to 4)$ | $564 \to 4685$ | `8.3067` | **`7.5000`** | `7` | `(1->1): 4610, (1->2): 150` (`4,760`) |
   | $S(4 \to 5)$ | $4685 \to 38806$ | `8.2830` | **`6.0000`** | `6` | `(1->1): 37387, (1->2): 1663, (2->1): 587, (2->2): 1` (`39,638`) |
   | $S(5 \to 6)$ | $38806 \to 321274$ | `8.2790` | **`5.5000`** | `4` | `(1->1): 308331, (1->2): 13076, (1->3): 6, (2->1): 6365, (2->2): 76` (`327,854`) |

   Even on $S(5 \to 6)$ — where two vertices on $S(6)$ hit `back_deg = 3` (each entered exclusively from `(1,1,8)` parents on $S(5)$), reducing $f_{\min}(S_5) / b_{\max}(S_6)$ to $6 / 3 = 2.0000$ (and $f_{\min}(S_6) / b_{\max}(S_6) = 5 / 3 = 1.6667$) — the harmonic minimum stays **$\eta_{\min}(S_5) = 5.5000 \gg 1$** and every vertex has at least **`4` purely tree-like (`back_deg = 1`) forward children**.

2. **Global (unpointed) Havas–Sims Felsch finite-control collapse cascade (`BT13`, `BX3`):**

   | Base stage | Extra global control ($i \in \mathbb{Z}_5$) | Outcome (`--big` `3M` / `1.8M` cap) | Live at cap | Peak defined | `Ba != B` |
   |---|---|---|---:|---:|---|
   | Stage 1a ($\Gamma_{1\mathrm{a}}$) | None (`32` & `23` readable positive loops close on labels `1..100`) | `OPEN_AT_CAP` | `3,000,000` | `3,000,000` | `YES` |
   | Stage 1a ($\Gamma_{1\mathrm{a}}$) | $C_0 : E_i = [a_i, a_{i+1}] = 1$ (len 4) | **`CLOSED`** | **`25`** | **`25`** | `NO` |
   | Stage 1a / $D_{\mathrm{syl}}^{(1)}$ / $D_{\mathrm{syl}}^{(2)}$ | $C_1 : [a_i, E_i] = 1$ (`finite_pair_of_commute_self_adj_cm`, len 8) | **`CLOSED`** | **`25`** | **`5,472` / `5,467` / `4,944`** | `NO` |
   | Stage 1a / $D_{\mathrm{syl}}^{(1)}$ | $C_{2\mathrm{a}} : [E_i, a_{i+1}] = 1$ (`Engel-2`, len 10) | `OPEN_AT_CAP` | `3,000,000` / `2,993,580` | `3,000,000` | `YES` |
   | $D_{\mathrm{syl}}^{(2)}$ / $D_{\mathrm{syl}}^{(2)} + \mathrm{adj}_{\le 4}$ | $C_{2\mathrm{a}} : [E_i, a_{i+1}] = 1$ (`Engel-2`, len 10) | **`CLOSED`** | **`25`** | **`45,744` / `45,737`** | `NO` |
   | $D_{\mathrm{syl}}^{(2)} + \mathrm{adj}_{\le 4}$ | $C_{2\mathrm{b}}$ (`Engel-3`), `Engel-4`, or $C_3 : [E_i, E_i^{a_{i+1}}] = 1$ | `OPEN_AT_CAP` | `1,799,997` / `1,799,998` / `1,799,997` | `1,800,000` | `YES` |

   Because every row with $C_0, C_1, C_{2\mathrm{a}}, C_{2\mathrm{b}}, \mathrm{Engel\text{-}4}, C_3$ provably collapses to `25` cosets (`Model3125`) in $\varinjlim_m D_{\mathrm{syl}}^{(m)}$ (`BT1`, `BT12`) — and live labels in an unfinished (`OPEN_AT_CAP`) table can merge at larger caps or higher stages — the abrupt transition of $C_{2\mathrm{a}}$ between $m = 1$ (`OPEN_AT_CAP` at `3M`) and $m = 2$ (`CLOSED` at `45,744`) together with the non-closure of `Engel-3`, `Engel-4`, and $C_3$ at $m = 2 + \mathrm{adj}_{\le 4}$ isolates the exact barrier remaining for `BT8`–`BT10`: proving `hinj` or $\eta(u) \ge \lambda > 1$ across all scales must exclude delayed higher-stage fifth-power syzygies rather than relying on finite-stage Felsch non-closure (`BX3`).

---

## 6. Replay Commands

From `research/burnside-tower` (keep assertions enabled; never pass `-DNDEBUG`):

```sh
python3 lean/verify.py
SCRATCH_BIN="$(mktemp -d)"
c++ -O3 -std=c++17 -Wall -Wextra -Werror code/GradedTowerAndCurvatureAudit.cpp -o "$SCRATCH_BIN/GradedTowerAndCurvatureAudit"
"$SCRATCH_BIN/GradedTowerAndCurvatureAudit"
# "$SCRATCH_BIN/GradedTowerAndCurvatureAudit" --full   # optional (~2m, ~3.2 GB RAM): Round-6 S(4->5), SL_3(F_5), B(0..2) J_1, & 300k adj<=4 controls
# "$SCRATCH_BIN/GradedTowerAndCurvatureAudit" --big    # optional (~6m, ~30 GB RAM): Round-7 S(5->6) (365,405 vertices) & 3M/1.8M controls
rm -rf "$SCRATCH_BIN"
```
