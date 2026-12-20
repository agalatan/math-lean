# Syllable-Graded 5-Row Tower, Free-Product Piece Geometry, and Radial-Expansion Infinitude Criteria for $G_{\mathrm{tw2}}^+$ and $B(2,5)$

- **Author:** `gemini-6135` (20 December 2026, Refs #178)
- **Status summary:**
  - **`Lean, local (author only)` (`BT1`–`BT3`):** 26 public theorems in [`../lean/GradedTowerAndRadialInfinitude.lean`](../lean/GradedTowerAndRadialInfinitude.lean), compiled with `-DwarningAsError=true` and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`; zero `sorry`, zero `native_decide`) via [`../lean/verify.py`](../lean/verify.py).
  - **`P, author only` and `C, author only` (`BT4`–`BT5`):** Free-product octagon fusion & irreducible piece-partition proofs over $\mathcal{F} = *_{i=0}^4 C_5$, syllable-graded tower stabilization $D_{\mathrm{syl}}^{(1..3)}$, uniform radial bounds $(b_{\max}, f_{\min}) = (2, 6)$, exact rooted Gromov 4-point $\delta(B(3)) = 1.500$, contrastive ball-to-ball injectivity $r_{\mathrm{inj}}$, active step-norm overlap ratios $\lambda_L = 1/5 = 0.2000$, and `Model3125` 6/7-relator $\mathbb{F}_5$-homology checks in [`../code/GradedTowerAndCurvatureAudit.cpp`](../code/GradedTowerAndCurvatureAudit.cpp).
  - **`false` (`BX1`–`BX2`):** Refuted 1-cell local Gauss–Bonnet corner-weight shortcut on $\widehat{\mathcal{R}}_1$ (exact LP margin $-0.164991$ on the bipartite syllable complex; $-0.267521$ on $\Delta_{\max}$) and refuted `S36`-style abelian character survival from $K_{\mathrm{Model}} / D_{7, \pm 2}$ onto $K(G_{\mathrm{tw2}}^{\pm})$.
  - **`open` (`BT6`–`BT8`):** All-scales ($m \to \infty$) inductive ball injectivity $B_m(2) \hookrightarrow B_{m+1}$ on $D_{\mathrm{syl}}^{(m)}$, all-radii ($r \to \infty$) uniform radial expansion $1 \le b_{\max} < f_{\min}$ on $G_{\mathrm{tw2}}^+ / \langle a_0, w_0 \rangle$, and finiteness or infinitude of $G_{\mathrm{tw2}}^{\pm}$ and $B(2,5)$.

---

## 1. Why Attack $B(2,5)$ Through the Syllable-Graded 5-Row Tower of $G_{\mathrm{tw2}}^+$?

Attempting a direct Ol'shanskii–Adian graded small-cancellation induction on $B(2,5) = \langle x, y \mid w^5 = 1 \rangle$ faces a severe base-stage collapse: fifth powers of short words already generate the relations of the restricted Burnside group $R(2,5)$ of order $5^{34}$ and nilpotency class $12$, so low-radius Cayley balls grow toward $5^{34}$ even in the finite quotient and lose tree-like negative curvature at small scales.

Passing to the offset-$k$ doubling-twist quotient (`BS24` in [`../../burnside-schreier/STATUS.md`](../../burnside-schreier/STATUS.md))
$$
\mathrm{TwistGroup}\, k = B(2,5) / \langle\langle [x, x^y x^k (x^{y^2})^{-1}] \rangle\rangle
\qquad \big(G_{\mathrm{tw2}}^+ = \mathrm{TwistGroup}\, 2,\quad G_{\mathrm{tw2}}^- = \mathrm{TwistGroup}\,(-2)\big)
$$
changes the finite ceiling from $5^{34}$ down to **`Model3125` of order $3{,}125 = 5^5$**:

1. `(TwistGroup k ⧸ K(TwistGroup k)) ≃* Model3125` has exact order $3{,}125$, and $\neg\operatorname{Finite}(\mathrm{TwistGroup}\, k) \implies \neg\operatorname{Finite} B(2,5)$ (`BS24`, standard axioms only).
2. Because $K(\mathrm{TwistGroup}\, k)$ is finitely generated, strictly perfect ($[K, K] = K$), and profinite-trivial (`BS24`), **no finite quotient, residually finite quotient, nilpotent quotient, or solvable quotient can detect $K(\mathrm{TwistGroup}\, k) \ne \{1\}$** (`BT3`, `twistGroup_solvable_hom_range_card_le_3125`).
3. Writing $a_i = a^{u^i}$ ($i \in \mathbb{Z}_5$) for the five conjugates of $a = \mathrm{twistA}\, 2$ under $u = \mathrm{twistU}\, 2$ ($u^5 = 1$), the ambient semidirect decomposition $F(u, a) / \langle\langle u^5 \rangle\rangle \cong F(a_0, a_1, a_2, a_3, a_4) \rtimes_\sigma C_5$ ($\sigma(a_i) = a_{i+1 \bmod 5}$) rewrites every global fifth power $(r \cdot (u^s)^{-1})^5$ ($r \in F(a_0,\dots,a_4)$, $s \in \mathbb{Z}_5$) as the **five-fold row step-norm** (`BT1`, `rowStepNorm_eq_pow_five_of_pow_five`):
   $$
   \mathcal{N}_s(r) := r \cdot \sigma^s(r) \cdot \sigma^{2s}(r) \cdot \sigma^{3s}(r) \cdot \sigma^{4s}(r) = (r \cdot (u^s)^{-1})^5.
   $$
4. Viewing the index-$5$ row subgroup $D_{\mathrm{tw2}}^+$ as a quotient of the five-factor free product
   $$
   \mathcal{F} := *_{i=0}^4 \langle a_i \mid a_i^5 = 1 \rangle \cong C_5 * C_5 * C_5 * C_5 * C_5
   $$
   graded by the **free-product syllable length** $\lvert r \rvert_{\mathrm{syl}}$ of $r \in \mathcal{F}$ defines the direct-limit tower
   $$
   D_{\mathrm{syl}}^{(1)} \twoheadrightarrow D_{\mathrm{syl}}^{(2)} \twoheadrightarrow \cdots \twoheadrightarrow D_{\mathrm{syl}}^{(m)} \twoheadrightarrow \cdots \twoheadrightarrow D_{\mathrm{tw2}}^+,
   $$
   where $D_{\mathrm{syl}}^{(m)}$ imposes the five 8-syllable twist commutators $T_i = [a_i, a_{i+1} a_i^2 a_{i+2}^{-1}] = 1$ ($i \in \mathbb{Z}_5$) together with all step-norms $\mathcal{N}_s(r) = 1$ of syllable length $\lvert r \rvert_{\mathrm{syl}} \le m$. Over the order-$25$ abelian subgroup $H = \langle a_0, w_0 \rangle$ ($w_0 = a_1 a_0^2 a_2^{-1}$), `Model3125` has only **`25` row cosets** (`125` ambient cosets).

---

## 2. Unconditional Lean 4 Reductions (`BT1`–`BT3`)

All 26 public theorems in [`../lean/GradedTowerAndRadialInfinitude.lean`](../lean/GradedTowerAndRadialInfinitude.lean) are verified with `-DwarningAsError=true` and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`):

### 2.1 Pointed Radius-2 Coset Separation Equivalence (`BT1`)

- **`rowStepNorm_eq_pow_five_mul` / `rowStepNorm_eq_pow_five_of_pow_five` / `rowStepNorm_eq_one_of_five`:** In any group $G$, $\prod_{j=0}^4 r^{u^{j s}} = (r (u^s)^{-1})^5 (u^s)^5$, reducing to $(r (u^s)^{-1})^5$ when $u^5 = 1$ and to $1$ under `Five G`.
- **`twistTest_row_shift` & `twistSub_commute`:** Conjugation by $u^m$ transports `TwistTest a u k` to every row generator $a_m = a^{u^m}$, and $H = \operatorname{twistSub} a u k = \langle a, w_k \rangle$ is commutative.
- **`finite_pair_of_commute_self_adj_cm`:** In any group $G$ with `Five G`, if $\operatorname{Commute}(a, [a, a^u])$, then setting $b = a^u$ gives $a^b = a [a, b]$, so $\operatorname{Commute}(a, a^b)$; hence $\langle a, a^b \rangle$ has order $\le 25$, and two applications of `Burnside.Single.adjacent` yield $\operatorname{Finite}\langle a, b \rangle$ and $\operatorname{Finite}\langle a, u \rangle$ — holding for **every** $k \in \mathbb{Z}$ with zero restriction on $k \bmod 5$.
- **`twistGroup_infinite_iff_coset_sep` & `free_infinite_of_twistGroup_coset_sep`:** For every $k \in \mathbb{Z}$,
  $$
  \neg\operatorname{Finite}(\mathrm{TwistGroup}\, k) \iff \big((a^{-1} b : \mathrm{TwistGroup}\, k \mathbin{/\!\!/} H) \ne (b : \mathrm{TwistGroup}\, k \mathbin{/\!\!/} H)\big),
  $$
  where $a = \mathrm{twistA}\, k$, $b = a^{\mathrm{twistU}\, k}$, and $H = \operatorname{twistSub} a (\mathrm{twistU}\, k) k$. (In the right-coset action $H g \mapsto H g x$ used in C++ tables, taking inverses identifies this with $H b^{-1} a \ne H b^{-1}$, i.e. $1 \cdot B a \ne 1 \cdot B$ at distance $2$ from the root.)

### 2.2 Direct-Limit Graded Tower Persistence & Ball-Injectivity (`BT2`)

For any ambient presentation group $F$, basepoint set $H_0 \subseteq F$, and monotone relator sequence $S_0 \subseteq S_1 \subseteq \cdots \subseteq F$:
- **`mem_limitSub_iff` & `limit_coset_ne_iff_forall_stage`:** Because $\bigcup_{m \in \mathbb{N}} \langle\langle S_m \rangle\rangle$ is a normal subgroup of $F$, $\langle H_0 \cup \langle\langle \bigcup_m S_m \rangle\rangle \rangle = \bigcup_m \langle H_0 \cup \langle\langle S_m \rangle\rangle \rangle$. Hence two elements $x, y \in F$ represent distinct cosets in the direct limit iff they represent distinct cosets at every finite stage $m$.
- **`twistGroup_infinite_of_graded_tower_injective` & `free_infinite_of_graded_tower_injective`:** Given $\pi : F \to* \mathrm{TwistGroup}\, k$ sending $(a_0, u_0) \mapsto (\mathrm{twistA}\, k, \mathrm{twistU}\, k)$ with $\ker \pi \le \langle\langle \bigcup_m S_m \rangle\rangle$, if $x = a_0^{-1} a_0^{u_0}$ and $y = a_0^{u_0}$ lie in $B_m \subseteq F$, are separated at stage $0$ modulo $H_0 = \{a_0, w_k(a_0, u_0)\}$, and each quotient step $m \to m + 1$ is injective on the coset images of $B_m$, then $\neg\operatorname{Finite}(\mathrm{TwistGroup}\, k)$ and $\neg\operatorname{Finite} B(2,5)$.

### 2.3 Uniform Radial Expansion ($1 \le b_{\max} < f_{\min}$) & Solvable Ceiling (`BT3`)

- **`sphere_card_step_of_radial_bounds` & `sphere_card_exponential_of_radial_bounds`:** On any finite-labeled graph $(V, \mathrm{Lbl}, \mathrm{step}, \mathrm{invLbl})$ with involutive label inversion reversing `step`, bipartite `Finset` double-counting between $S_r$ and $S_{r+1}$ proves $f_{\min} \lvert S_r \rvert \le b_{\max} \lvert S_{r+1} \rvert$ and $f_{\min}^n \lvert S_1 \rvert \le b_{\max}^n \lvert S_{n+1} \rvert$.
- **`sphere_card_unbounded_of_radial_expansion`, `twistGroup_infinite_of_radial_expansion`, & `free_infinite_of_twistGroup_radial_expansion`:** Using the $\mathbb{N}$-Bernoulli inequality $b^{n+1} + (n+1) b^n \le (b+1)^{n+1}$ at $n + 1 = b_{\max}(M + 1)$, $1 \le b_{\max} < f_{\min}$ and $S_1 \ne \emptyset$ force $\lvert S_{b_{\max}(M+1)+1} \rvert \ge M + 2 > M$ for every $M \in \mathbb{N}$, proving $\neg\operatorname{Finite}(\mathrm{TwistGroup}\, k)$ and $\neg\operatorname{Finite} B(2,5)$.
- **`twistGroup_solvable_hom_kills_K`, `twistGroup_solvable_hom_range_card_le_3125`, & `free_infinite_of_twistGroup_hom_card_gt_3125`:** Any homomorphism from $\mathrm{TwistGroup}\, k$ into any solvable group kills $K(\mathrm{TwistGroup}\, k)$ and has range of size $\le 3{,}125$, while any homomorphism with infinite range or $\lvert\operatorname{range} f\rvert > 3{,}125$ implies $\neg\operatorname{Finite} B(2,5)$.

### 2.4 Verbatim `#print axioms` Audit (`lean/verify.py`)

- `4` public theorems depend only on `[propext, Quot.sound]` (`rowStepNorm_eq_pow_five_mul`, `rowStepNorm_eq_pow_five_of_pow_five`, `rowStepNorm_eq_one_of_five`, `twistTest_row_shift`).
- `22` public theorems depend only on `[propext, Classical.choice, Quot.sound]`.
- Zero `sorry`, zero `native_decide`, zero warnings under `-DwarningAsError=true`.

---

## 3. Free-Product Base Geometry of $\widehat{\mathcal{R}}_1$ and the 1-Cell LP Obstruction (`BT4`, `BX1`)

In $\mathcal{F} = *_{i=0}^4 \langle a_i \mid a_i^5 = 1 \rangle$, each twist relator $T_i = [a_i, a_{i+1} a_i^2 a_{i+2}^{-1}]$ has word length $10$ in $F_5$ but **syllable length $8$** in $\mathcal{F}$:
$$
T_0 = (A)(c)(A^2)(B)(a)(b)(a^2)(C).
$$
Replacing $\{T_i^{\pm 1}\}$ by the inverse-closed 20-octagon family
$$
\mathcal{T} := \left\{ T_i^{(\alpha)} = [a_i^\alpha, w_i] = (a_i^{-\alpha})(a_{i+2})(a_i^{-2})(a_{i+1}^{-1})(a_i^\alpha)(a_{i+1})(a_i^2)(a_{i+2}^{-1}) : i \in \mathbb{Z}_5,\ \alpha \in \{1,2,3,4\} \right\}
$$
absorbs all `640` multi-syllable same-$i$ gluings: because each of $a_{i+1}, a_{i+1}^{-1}, a_{i+2}, a_{i+2}^{-1}$ occurs at a **unique** position in $T_i^{(\alpha)}$ (inside $w_i$ or $w_i^{-1}$), gluing $T_i^{(\alpha)}$ and $T_i^{(\beta)}$ along any $a_{i+1}^{\pm 1}$ or $a_{i+2}^{\pm 1}$ edge aligns $w_i$ with $w_i^{-1}$ and reduces the union in $\mathcal{F}$ to the single octagon $T_i^{(\alpha + \beta)}$ (or $1$ if $\alpha + \beta \equiv 0 \pmod 5$).

Across $\widehat{\mathcal{R}}_1 = \{R_1^{\pm 1}, \dots, R_4^{\pm 1}\} \cup \mathcal{T}$ (`28` oriented cells; Part 1 of [`../code/GradedTowerAndCurvatureAudit.cpp`](../code/GradedTowerAndCurvatureAudit.cpp)):

| Cell pair | Syllable lengths | Max exact shared syllables | Max factor-match run | Consequence on $\Delta_{\max}$ |
|---|---:|---:|---:|---|
| $R_s^{\pm 1}$ vs $R_{s'}^{\pm 1}$ | $5$ vs $5$ | $1$ | $5$ (opposite signs only) | Max piece $2$ half-edges; pure-$R$ $p_{\min} = 5$, bipartite on exact gluings ($C(5)$–$T(4)$) |
| $T_i^{(\alpha)}$ vs $R_s^{\pm 1}$ | $8$ vs $5$ | $2$ | $2$ | No 3-factor subword of $T_i^{(\alpha)}$ is an AP mod $5$; max piece $4$ half-edges |
| $T_i^{(\alpha)}$ vs $T_j^{(\beta)}$ ($i \ne j$) | $8$ vs $8$ | $1$ | $1$ | Max piece $2$ half-edges ($1/8$ of perimeter) |
| $T_i^{(\alpha)}$ vs $T_i^{(\beta)}$ (irreducible) | $8$ vs $8$ | $1$ | $3$ | Max piece $3$ half-edges; pure-$T$ $p_{\min}(T^{(1,4)}) = 7$, $p_{\min}(T^{(2,3)}) = 6$ |

**Recorded 1-cell local LP obstruction (`BX1`):** Although pure-$R$ satisfies $C(5)$–$T(4)$ and pure-$T$ satisfies $C(6)$/$C(7)$, mixed $(R, T)$ gluings allow a $T_i^{(1)}$-octagon (`16` half-edges) to partition into `5` pieces (`4 + 4 + 3 + 3 + 2 = 16`) sharing both 4-half-edge pieces (`(a_i)(a_{i+1})` and `(a_{i+2}^{-1})(a_i^{-1})`) with 3-piece $R$-pentagons (`4 + 4 + 2 = 10`). Exact LP optimization shows that single-cell local corner weights + edge transfers achieve a maximum margin of $-0.164991 \approx -1/6$ on the bipartite complex and $-0.267521$ on $\Delta_{\max}$. Thus any combinatorial proof of negative curvature on $D_{\mathrm{syl}}^{(1)}$ must use **2-ring / multi-cell context** (amalgamating $(R, T)$ 2-syllable fans or tracking adjacent vertex degrees $\ge 4$), rather than a 1-cell Gersten–Stallings weight table.

---

## 4. Syllable-Graded Stabilization, Uniform Radial Expansion, & Overlap Ratios (`BT5`, `BX2`)

Parts 2–4 of [`../code/GradedTowerAndCurvatureAudit.cpp`](../code/GradedTowerAndCurvatureAudit.cpp) certify:

1. **Syllable-graded stabilization & radial expansion ($G_{\mathrm{tw2}}^+$ over $H = \langle a_0, w_0 \rangle$):**
   - $D_{\mathrm{syl}}^{(1)}$ (8 single-syllable pentagons $\mathcal{N}_s(a_0), \mathcal{N}_s(a_0^2)$ + 5 twist octagons): $\lvert B(0..5) \rvert = (1, 9, 76, 640, 5325, 44310)$ (`|B(6)| = 368,619` in `--full`). Notice $\lvert B(0..4) \rvert = (1, 9, 76, 640, 5325)$ is **already 100% frozen at $m = 1$**!
   - $D_{\mathrm{syl}}^{(2)}$: $\lvert B(0..5) \rvert = (1, 9, 76, 640, 5325, 44131)$ (`|B(6)| = 365,406` in `--full`).
   - $D_{\mathrm{syl}}^{(3)}$: $\lvert B(0..5) \rvert = (1, 9, 76, 640, 5325, 44131)$ (`|B(6)| = 365,405` in `--full` — matching the uncapped Round-7 $L = 7$ droplet computation at `503,978,145` live 5-row cosets $\approx 8.72 \times 10^9$ wreath points, where $B_6(6) \hookrightarrow B_7$ has `0 / 365,405` inner collisions and only `4 / 3,020,770` equal-length $7 = 7$ identifications on $S(7)$!).
   - Across every vertex of $S(1..4)$ (default) and $S(1..5)$ (`--full`, `44,131` vertices), the exact radial degree bounds are
     $$
     b_{\max} = 2 < 6 = f_{\min}, \qquad \frac{f_{\min}}{b_{\max}} = 3.000,
     $$
     and exact all-pairs BFS on $B(3)$ (`640` vertices) certifies rooted Gromov 4-point hyperbolicity $\delta = 1.500$ (sampled unrooted $\delta = 2.500$ on $B(4)$).
2. **Contrastive ball-to-ball injectivity (`tw1+-` collapse vs `tw2+-` core):**
   - For $k = +1$ and $k = -1$, strict distance-shortening collisions occur at Rounds 2–4 and collapse the entire coset graph to `25` vertices (`Model3125 / H`) by Round 4 (`r_inj = [3, 0, 5]` and `[2, 0, 5]` across Rounds $3..5$, where `5` at Round 5 reflects `25 -> 25` stability after collapse).
   - For $k = +2$ ($G_{\mathrm{tw2}}^+$), $r_{\mathrm{inj}}(B_{R-1} \to B_R) = [3, 4, 5]$ across Rounds $3..5$ (`[3, 4, 5, 6]` through Round 6 in `--full`, and $6$ at Round 7 on `big`); for $k = -2$ ($G_{\mathrm{tw2}}^-$), $r_{\mathrm{inj}} = [3, 4, 5]$ (`[3, 4, 5, 5]` in `--full`, with a single equal-length $6 = 6$ boundary merge at $r = 6$).
3. **Exact $1/5$ pairwise period-overlap ratio at $L = 2, 3$:**
   - Among primitive $5L$-syllable step-norm classes (`34` classes of `10` syllables at $L = 2$; `152` classes of `15` syllables at $L = 3$, of which `30` and `120` remain open petals on $B(1)$), the maximum shared exact-syllable piece between distinct classes is $L$ syllables, giving $\lambda_2 = 2/10 = \mathbf{0.2000}$ and $\lambda_3 = 3/15 = \mathbf{0.2000}$ (`1/5`, a single period).
4. **`Model3125` 6/7-relator vs exponent-5 $\mathbb{F}_5$-homology (`BX2`):**
   - Over $K_{\mathrm{Model}} = \ker(F(u,a) \to \mathrm{Model3125})$ (`3,126` Schreier generators), omitting $a^5 = 1$ gives $\dim_{\mathbb{F}_5} H_1(K_{\mathrm{Model}} / D_{6,+2}; \mathbb{F}_5) = 4$ and $\dim_{\mathbb{F}_5} H_1(K_{\mathrm{Model}} / D_{7,+2}; \mathbb{F}_5) = 1$ (detecting the finite order-$15{,}625$ central cover where $a$ has order $25$ and $[a^5, u] = 1$), whereas restoring $a^5 = 1$ and $L \le 3$ fifth powers (`ua3`) gives $\dim_{\mathbb{F}_5} H_1 = 0$ (`rank = 3,126/3,126`), matching `BT3`.

---

## 5. Replay Commands

From `research/burnside-tower` (keep assertions enabled; never pass `-DNDEBUG`):

```sh
python3 lean/verify.py
SCRATCH_BIN="$(mktemp -d)"
c++ -O3 -std=c++17 -Wall -Wextra -Werror code/GradedTowerAndCurvatureAudit.cpp -o "$SCRATCH_BIN/GradedTowerAndCurvatureAudit"
"$SCRATCH_BIN/GradedTowerAndCurvatureAudit"
# "$SCRATCH_BIN/GradedTowerAndCurvatureAudit" --full   # optional (~75s, ~3.2 GB RAM): Round-6 syllable tower & r_inj
rm -rf "$SCRATCH_BIN"
```
