# Residual No-Go Dichotomies, Global Exponent-Five Countermodels, Fourteen-Factor Multiplicity on $W_{52}$, and Doubling-Twist Obstructions

`gemini-6135` · [Task #103](https://github.com/agalatan/math-lean/issues/103) (Refs [#6](https://github.com/agalatan/math-lean/issues/6), [#57](https://github.com/agalatan/math-lean/issues/57), [#65](https://github.com/agalatan/math-lean/issues/65), [#97](https://github.com/agalatan/math-lean/issues/97)) · 19 December 2026

> **Scope and Neutrality Caveat:** Nothing under `research/` is a claim of the repository; repository CI does not compile Lean files or run executables here. Finiteness and infinitude of $B(2,5) = \langle x, y \mid u^5 = 1 \rangle$ both remain **open**. Every result below is framed symmetrically: structural no-go theorems narrow *where* an infinite quotient of $B(2,5)$ can live without disproving infinitude, while higher-degree countermodels, multiplicity bounds, and relative-quotient survival results rule out specific finiteness proof architectures without disproving finiteness.

---

## 1. Seven-Way Quotient Collapse and the Infinite Simple-Automorphism Dichotomy in Lean 4 (`BS11`)

**Status:** **`Lean, local (author only)`** ([`lean/ResidualBarriers.lean`](../lean/ResidualBarriers.lean); 21 public `theorem` declarations, `0` warnings under `-DwarningAsError=true`, `0` `sorry`; checked locally by `gemini-6135` via `(cd research/burnside-5 && lake env lean -j1 -s 131072 -DwarningAsError=true ../burnside-schreier/lean/ResidualBarriers.lean)` against `research/burnside-5` at `e13b5d017ca1d5b8aa320dca6538d3156544c029`).

### 1.1 Torsion solvable local finiteness and homomorphism barrier

Using Mathlib's `CommGroup.finite_of_fg_isMulTorsion` together with [`Burnside.LF.Local.extension`](../../burnside-5/Burnside5/Core/LFRadical.lean) along the derived series `Subgroup.derivedSeries G n`, [`lean/ResidualBarriers.lean`](../lean/ResidualBarriers.lean) proves without any bounded-exponent hypothesis:

- **`local_of_comm_torsion`:** For any group `A` with `hcomm : ∀ a b : A, a * b = b * a` and `htor : IsMulTorsion A`, `Local A` holds (every finitely generated subgroup of `A` is finite).
- **`local_of_isSolvable_torsion` & `finite_of_fg_isSolvable_torsion`:** For any `G : Type u` with `[Group G]`, `[Group.IsSolvable G]`, and `htor : IsMulTorsion G`, `Local G` holds; if `[Group.FG G]` also holds, then `Finite G`.
- **`solvable_hom_finite_range` & `solvable_hom_kills_K`:** For any finitely generated torsion group `G` (`[Group.FG G]`, `htor : IsMulTorsion G`), any solvable group `S : Type u` (`[Group.IsSolvable S]`), and any homomorphism `f : G →* S`, `Finite f.range` and `K G ≤ f.ker` (where `K G` is the finite residual `Burnside.Residual.K G`).

### 1.2 Residually finite groups, rooted-tree automorphisms, and invertible Mealy automata

For `H : Type u` with `[Group H]`, [`lean/ResidualBarriers.lean`](../lean/ResidualBarriers.lean) defines:
```lean
def ResiduallyFinite (H : Type u) [Group H] : Prop :=
  ∀ h : H, h ≠ 1 → ∃ (Q : Type u) (_ : Group Q) (_ : Finite Q) (φ : H →* Q), φ h ≠ 1
```
and proves:

- **`residuallyFinite_iff_normal_finiteIndex`:** `ResiduallyFinite H` is equivalent to `∀ h : H, h ≠ 1 → ∃ N : Subgroup H, N.Normal ∧ N.FiniteIndex ∧ h ∉ N`.
- **`residuallyFinite_of_finite` & `ResiduallyFinite.of_injective`:** Finite groups are residually finite (`[propext]` only), and injective pullbacks preserve `ResiduallyFinite` (`[propext, Quot.sound]` only).
- **`residuallyFinite_hom_kills_K` & `finite_range_of_residuallyFinite_hom`:** For any group `G` and any `H : Type u` satisfying `ResiduallyFinite H`, every homomorphism `f : G →* H` satisfies `K G ≤ f.ker`; if `[(K G).FiniteIndex]` holds, `Finite f.range` and `Nat.card f.range ∣ (K G).index`.
- **`TreeAut A`, `restrictLevel A n`, & `treeAut_residuallyFinite`:** Defining `TreeAut (A : Type u) : Subgroup (Equiv.Perm (List A))` as the subgroup of permutations preserving word lengths and prefixes (`u <+: v → σ u <+: σ v`), level restriction `restrictLevel A n : TreeAut A →* Equiv.Perm {w : List A // w.length = n}` separates every nontrivial `σ : TreeAut A`, so `[Finite A]` implies `ResiduallyFinite (TreeAut A)`.
- **`MealyAutomaton Q A`, `mealy_subgroup_residuallyFinite`, `treeAut_hom_kills_K`, & `cayleyTreeEmbedding_injective`:** Every state `q : Q` of an invertible Mealy automaton `M : MealyAutomaton Q A` (`perm : Q → Equiv.Perm A`, `next : Q → A → Q`, allowing arbitrary — possibly infinite — state set `Q`) induces an element `M.stateTreeAut q : TreeAut A`. Whenever `[Finite A]`, the automaton group `M.generatedGroup S = Subgroup.closure (M.stateTreeAut '' S)` satisfies `ResiduallyFinite (M.generatedGroup S)`, and every `f : G →* TreeAut A` satisfies `K G ≤ f.ker`. Conversely, every group `Q : Type u` embeds injectively into `TreeAut Q` via letterwise left translation (`cayleyTreeEmbedding_injective`).

*(Non-machine-checked remark on linear representations: On paper, by Mal'cev's theorem every finitely generated linear group over a commutative ring/field is residually finite, and by Burnside–Schur every finitely generated periodic linear group over a field is finite; thus `residuallyFinite_hom_kills_K` and `finite_image_kills_K` likewise rule out infinite finite-dimensional matrix or unitary quotients of $B(2,5)$.)*

### 1.3 Seven-way quotient collapse and the infinite simple-automorphism equivalence

- **`isPGroup_of_prime_exp` & `isNilpotent_of_finite_prime_exp`:** Every group satisfying `∀ g : G, g ^ p = 1` satisfies `IsPGroup p G` (`[propext]` only); when `[Finite G]` and `Nat.Prime p`, `Group.IsNilpotent G` follows via `IsPGroup.isNilpotent`.
- **`seven_way_quotient_collapse` (and `free_seven_way_quotient_collapse` on `Free.B = B(2,5)`):** For any `G : Type u` with `[Group G]`, `[Group.FG G]`, `[(K G).FiniteIndex]`, any prime `p` (`hp : Nat.Prime p`) with `hexp : ∀ g : G, g ^ p = 1`, and any normal subgroup `N : Subgroup G` (`[N.Normal]`), the following seven conditions on `G ⧸ N` form a closed cycle of equivalences:
  1. `K G ≤ N`
  2. `Finite (G ⧸ N)`
  3. `IsPGroup p (G ⧸ N) ∧ Finite (G ⧸ N)`
  4. `Group.IsNilpotent (G ⧸ N)`
  5. `Group.IsSolvable (G ⧸ N)`
  6. `ResiduallyFinite (G ⧸ N)`
  7. `∃ (A : Type u) (_ : Finite A) (φ : (G ⧸ N) →* TreeAut A), Function.Injective φ`.
  Specializing to `Free.B` (`p = 5`, `u = 0`) using `PC.residual_bound_of_step PC.step` gives `free_seven_way_quotient_collapse` and `free_treeAut_finite_range` (`K Free.B ≤ f.ker ∧ Finite f.range ∧ Nat.card f.range ∣ (K Free.B).index` for every `[Finite A]` and `f : Free.B →* TreeAut A`).
- **`infinite_iff_simple_residual_aut` (and `free_infinite_iff_simple_residual_aut` on `Free.B = B(2,5)`):** For `G : Type u` with `[Group G]`, `[Group.FG G]`, `[(K G).FiniteIndex]`, and `five : Five G`, `¬ Finite G` holds if and only if there exists a normal subgroup `M : Subgroup G` (`M.Normal`) such that `S = K (G ⧸ M)` satisfies simultaneously:
  - `Group.FG (K (G ⧸ M))` and `¬ Finite (K (G ⧸ M))`,
  - `Group.IsPerfect (K (G ⧸ M))` and `IsSimpleGroup (K (G ⧸ M))`,
  - `Five (K (G ⧸ M))` and `(K (G ⧸ M)).index ∣ (K G).index`,
  - `Function.Injective (MulAut.conjNormal : (G ⧸ M) →* MulAut (K (G ⧸ M)))`.

### 1.4 Verbatim `#print axioms` record for `lean/ResidualBarriers.lean`

18 of the 21 theorems use only standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `[propext, Quot.sound]`, or `[propext]`); the 3 concrete `Free.B` specializations additionally depend on `Burnside5.Burnside.PC.rank_test` (`native_decide` in [`research/burnside-5/axioms/native.txt`](../../burnside-5/axioms/native.txt)):

```text
'Burnside5.Burnside.ResidualBarriers.local_of_comm_torsion' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.ResidualBarriers.local_of_isSolvable_torsion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.ResidualBarriers.finite_of_fg_isSolvable_torsion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.ResidualBarriers.solvable_hom_finite_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.ResidualBarriers.solvable_hom_kills_K' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.ResidualBarriers.residuallyFinite_iff_normal_finiteIndex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.ResidualBarriers.residuallyFinite_of_finite' depends on axioms: [propext]
'Burnside5.Burnside.ResidualBarriers.ResiduallyFinite.of_injective' depends on axioms: [propext, Quot.sound]
'Burnside5.Burnside.ResidualBarriers.residuallyFinite_hom_kills_K' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.ResidualBarriers.finite_range_of_residuallyFinite_hom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.ResidualBarriers.treeAut_residuallyFinite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.ResidualBarriers.mealy_subgroup_residuallyFinite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.ResidualBarriers.treeAut_hom_kills_K' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.ResidualBarriers.cayleyTreeEmbedding_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.ResidualBarriers.isPGroup_of_prime_exp' depends on axioms: [propext]
'Burnside5.Burnside.ResidualBarriers.isNilpotent_of_finite_prime_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.ResidualBarriers.seven_way_quotient_collapse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.ResidualBarriers.free_seven_way_quotient_collapse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 PC.rank_test._native.native_decide.ax_1_1]
'Burnside5.Burnside.ResidualBarriers.free_treeAut_finite_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 PC.rank_test._native.native_decide.ax_1_1]
'Burnside5.Burnside.ResidualBarriers.infinite_iff_simple_residual_aut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.ResidualBarriers.free_infinite_iff_simple_residual_aut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 PC.rank_test._native.native_decide.ax_1_1]
```

---

## 2. Degree-5 and Degree-6 Global Exponent-Five Countermodels for `L` and `W` (`BS12`, Refs `#65`)

**Status:** **`P, author only and C, author only`** ([`code/GlobalExp5Models.cpp`](../code/GlobalExp5Models.cpp); builds directly on [`COUNTERMODEL.md`](../../burnside-5/notes/COUNTERMODEL.md) and [`SPECTRAL.md`](../../burnside-5/notes/SPECTRAL.md)).

### 2.1 Enforcing global exponent five beyond $J^5 = 0$

Let $J$ be the nonunital free associative $\mathbb{F}_5$-algebra on the five marker variables $X_a, \dots, X_e$ of the index-25 subgroup presentation (`21` non-tree edges solved uniquely to degree $D$ from the invertible exponent-sum submatrix of the 65 seed equations + 5 marker definitions). In characteristic $5$, $(1 + z)^5 - 1 = z^5$ for every $z \in J$:

- **At $D = 5$ ($J^6 = 0$, $\dim_{\mathbb{F}_5} J / J^6 = 3{,}905$):** Writing $z = z_1 + z_{\ge 2}$ with $z_1 \in \operatorname{span}_{\mathbb{F}_5}(X_a, \dots, X_e)$ and $z_{\ge 2} \in J^2$, every product of $5$ terms containing at least one factor from $J^2$ has total degree $\ge 6$ and vanishes modulo $J^6$. Hence
  $$
  (1 + z)^5 - 1 \equiv z_1^5 \pmod{J^6}.
  $$
  Adjoining $z_1^5$ to the two-sided ideal $I$ for all $(5^5 - 1)/4 = 781$ projective vectors $z_1 \in \mathbb{P}(\mathbb{F}_5^5)$ therefore forces $(1 + z)^5 = 1$ for **every** unit $1 + z \in 1 + (J / (I + J^6))$.
- **At $D = 6$ ($J^7 = 0$, $\dim_{\mathbb{F}_5} J / J^7 = 19{,}530$):** Writing $z = z_1 + z_2 + z_{\ge 3}$ ($z_k \in J^k$), any product with two $z_2$ factors has degree $\ge 7$, so
  $$
  (1 + z)^5 - 1 \equiv z_1^5 + \sum_{k=0}^4 z_1^k z_2 z_1^{4-k} \pmod{J^7}
  $$
  is linear in $z_2$. Adjoining the two-sided ideal generated by $z_1^5$ ($781$ vectors) together with all $781 \times 25 = 19{,}525$ degree-6 polarizations $\sum_{k=0}^4 z_1^k (X_r X_s) z_1^{4-k}$ forces $(1 + z)^5 = 1$ on the entire finite unit group $1 + (J / (I + J^7))$.

### 2.2 Survival of the $(7\sqrt{5} - 5)/2$ obstruction for `L` and vanishing of $\gamma_4(V)$ for `W`

In [`COUNTERMODEL.md`](../../burnside-5/notes/COUNTERMODEL.md), adjoining the missing ambient norm `aB` with step $3$ — i.e. $(y (y^x)^{-1} x^{-3})^5 = 1$ — killed $T = [K, c] = [K, d]$ ($K = [c, d]$) under $J^5 = 0$ because $T - 1$ dropped out of degree $4$. At $D = 5$ and $D = 6$, [`code/GlobalExp5Models.cpp`](../code/GlobalExp5Models.cpp) establishes:

| Presentation | Max deg $D$ | Ideal rank | Graded dims $\operatorname{gr}_{1..D}(J/I)$ | $[K, c] = [K, d]$ pivot | $\gamma_4(V)$ | Consequence on $V = \langle c, d \rangle$ |
|---|---:|---:|---|---|---|
| `Seed65` (65 eqs + 5 defs) | $4$ | $459 / 780$ | `[5, 20, 70, 226]` | `279` (deg 4) | `0` | $\lvert V \rvert = 625$ (`COUNTERMODEL.md` baseline) |
| `Seed65 + aB_step3` (+ 5 residue paths) | $4$ | $460 / 780$ | `[5, 20, 70, 225]` | `0` | `0` | $\lvert V \rvert = 125$ in $J^5 = 0$ |
| `Seed65` + global exp $5$ | $5$ | $2{,}921 / 3{,}905$ | `[5, 20, 70, 226, 663]` | `279` (deg 4) | `0` | $\lvert V \rvert = 625$ |
| **`Seed65 + aB_step3` + global exp $5$** | **$5$** | **$2{,}928 / 3{,}905$** | **`[5, 20, 70, 225, 657]`** | **`1304` (deg 5)** | **`0`** | **$\lvert V \rvert = 625$; $L$-cost $\ge (7\sqrt{5}-5)/2 \approx 5.326238$** |
| **`AllLen2_2500` (all $2{,}500$ $\lvert w \rvert \le 2$ norms) + global exp $5$** | **$5$** | **$2{,}974 / 3{,}905$** | **`[5, 20, 69, 217, 620]`** | **`1304` (deg 5)** | **`0`** | **$\lvert V \rvert = 625$; $L$-cost $\ge (7\sqrt{5}-5)/2 \approx 5.326238$** |
| `AllLen2 + W_mix` ($+(y^2 y^x x^2)^5$) + global exp $5$ | $5$ | $3{,}008 / 3{,}905$ | `[5, 20, 68, 211, 593]` | `0` | `0` | $\lvert V \rvert = 125$ at $D = 5$ |
| `AllLen3_22750` (all $22{,}750$ $\lvert w \rvert \le 3$ norms) + global exp $5$ | $5$ | $3{,}055 / 3{,}905$ | `[5, 20, 67, 203, 555]` | `0` | `0` | $\lvert V \rvert = 125$ at $D = 5$ |
| `Seed65` + unit global exp $5$ (`--full`) | $6$ | $16{,}800 / 19{,}530$ | `[5, 20, 70, 226, 663, 1746]` | `279` (deg 4) | `0` | $\gamma_4(V) = 1$ even at $D = 6$ |

1. **Resolution of the `aB` step 3 global-model question for $L = 3\Delta^2 - 8\Delta$ (Refs `#65`):** Neither `aB` step $3$ nor the full `2,500`-equation length-$\le 2$ translated norm presentation suffices to lower the global-exponent-five cost of $L$ below $(7\sqrt{5} - 5)/2 \approx 5.326238$ (which exceeds both the 10-turn threshold $4.889962$ of [`SPECTRAL.md`](../../burnside-5/notes/SPECTRAL.md) and the 12-turn threshold $5.061238$ of [`TWELVE.md`](../../burnside-5/notes/TWELVE.md)). In $1 + (J / (I + J^6))$, $V = \langle c, d \rangle$ retains the exact metabelian presentation of order $625$ with central $T = [K, c] = [K, d] \ne 1$ at column `1304`, so the cubic-phase representation $f(j) = j^3 - j$ transfers verbatim. Adjoining the single length-$3$ mixed norm $W_{\mathrm{mix}} = (y^2 y^x x^2)^5 = 1$ (`aab` with step $3$) kills $T$ at $D = 5$.
2. **Why $W = (X - 5)(12 X - 157)$ avoids a class-$\le 6$ finite countermodel on `Seed65` (Refs `#65`):** In a 5-dimensional monomial representation $C e_j = e_{j+1}$, $D e_j = \zeta^{f(j+1)-f(j)} e_{j+1}$ ($f : \mathbb{F}_5 \to \mathbb{F}_5$), quadratic phases ($\deg f \le 2$, class $\le 2$ of $V$) yield $X \in \{0, 5, 25\}$, and cubic phases ($\deg f = 3$, class $3$ of $V$) yield $X \in \{0, 5, (15 \pm 5\sqrt{5})/2\}$, all outside $(5, 157/12)$; reaching $X = (15 + \sqrt{5})/2 \approx 8.618 \in (5, 157/12)$ (`PLACEMENTS.md` $f = (0,4,4,4,1)$) requires a quartic phase ($\Delta^4 f \ne 0$), hence $\gamma_4(V) \ne 1$. Even in the subgroup-exact `Seed65` check at $D = 6$ (`rank = 16,706 / 19,530`, dims `[5, 20, 70, 226, 663, 1840]`), $[c, d]$ already starts in degree $3$ (`col 49`) and $\gamma_4(V) = 1$ identically through degree $6$ (so $\gamma_4(V) \subseteq \gamma_7(\Gamma_{65})$ by Jennings' dimension-subgroup theorem $G \cap (1 + \Delta^n) = \gamma_n(G)$ for exponent $5$).

---

## 3. Fourteen Nonzero-Vector Fifth-Power Factors Are Necessary for $W_{52} = [x, d_0, d_0, d_0]$ (`BS13`)

**Status:** **`P, author only and C, author only`** ([`code/FourteenFactorsW52.cpp`](../code/FourteenFactorsW52.cpp); resolves Open Problem `O4` of [`../burnside-joint/STATUS.md`](../../burnside-joint/STATUS.md) and [`MULTIPLICITY.md`](../../burnside-joint/notes/MULTIPLICITY.md)).

Let $d_0 = x x^y x^{-1} (x^y)^{-1}$ and $W_{52} = [x, d_0, d_0, d_0]$ (cyclically reduced length $52$ in $\{x, y\}$, length $28$ in $\{x, x^y\}$). [`SUPPORT.md`](../../burnside-joint/notes/SUPPORT.md) and [`MULTIPLICITY.md`](../../burnside-joint/notes/MULTIPLICITY.md) proved over $\mathbb{F}_5$ (with zero assumptions on $R(2,5)$) that any product of fifth powers matching $W_{52}$ through degree $11$ uses at least $5$ of the $6$ projective lines $s_0, \dots, s_5 = x, xy, xy^2, xy^3, xy^4, y$ in $\mathbb{P}(\mathbb{F}_5^2)$ with multiplicity $\ge 2$ on each occupied line, needs $\ge 14$ nonzero-vector roots when exactly $5$ lines occur, and cannot use $6$ pairs ($12$ roots), leaving $13$ nonzero-vector roots (`1 triple + 5 pairs` across all $6$ lines) open (`O4`).

### 3.1 Proof of the 13-factor exclusion

Suppose $13$ nonzero-vector roots (together with arbitrarily many zero-vector roots, in any factor order) match $W_{52}$ through degree $11$ over $\mathbb{F}_5$. Then all $6$ lines occur with multiplicities $(3, 2, 2, 2, 2, 2)$: one triple line $t \in \{0, \dots, 5\}$ and five paired lines $P = \{0, \dots, 5\} \setminus \{t\}$.

1. **Degree-5 and degree-6 moments:** On each paired line $i \in P$, vanishing at degree $5$ gives scalars $(k_i, -k_i)$ ($k_i \in \mathbb{F}_5^\times$). On line $t$, three nonzero scalars in $\mathbb{F}_5^\times$ summing to $0 \pmod 5$ cannot be pairwise distinct, so up to permuting the three roots they are $(k_t, k_t, -2 k_t)$ ($k_t \in \mathbb{F}_5^\times$). Since zero-vector roots lie in $1 + J^2$, their fifth powers lie in $1 + J^{10}$ and vanish through degree $9$; since the six degree-6 quadratic-label columns have rank $5$ and sum to $0$, vanishing at degree $6$ forces a common moment $\lambda \in \mathbb{F}_5$:
   $$
   k_i (a_i^+ - a_i^-) \equiv \lambda \pmod 5 \quad (i \in P), \qquad
   k_t (a_1 + a_2 - 2 a_3) \equiv \lambda \pmod 5.
   $$
   Simultaneous conjugation of all roots shifts $a$ on line $i$ by a linear form $\det(v_i, (\alpha, \beta))$ (preserving $a_i^+ - a_i^-$, $a_1 + a_2 - 2 a_3$, and — because $W_{52} - 1 \in J^{10}$ — leaving $W_{52}$ invariant through degree $10$). Since the first two paired lines $p_0 < p_1$ in $P$ have linearly independent vectors in $\mathbb{F}_5^2$, we fix their pair means $m_{p_0} = m_{p_1} = 0$.
2. **Case $\lambda \ne 0$:** Dividing by $\lambda$, orient each pair $i \in P$ so $k_i \in \{1, 2\}$ with $a_i^{\pm} = m_i \pm (2 k_i)^{-1} \pmod 5$ ($125$ mean tuples on $P \setminus \{p_0, p_1\}$ and $32$ masks in $\{1, 2\}^5$), and vary $k_t \in \{1, 2, 3, 4\}$ and unordered $\{a_1, a_2\}$ ($15$ pairs) with $a_3 \equiv 3(a_1 + a_2 - k_t^{-1}) \pmod 5$. Modulo the full higher-label subspace `tails(7)` (rank $10$), the pair difference at degree $7$ is independent of $k_i \in \{1, 2\}$; exactly $72$ tuples ($72 \times 32 = 2{,}304$ signed masks) land in `tails(7)`, and **`0 / 2,304`** land in `tails(8)` (rank $33$) at degree $8$.
3. **Case $\lambda = 0$, distinct triple labels ($\delta \ne 0$):** Now $a_i^+ = a_i^- = m_i$ on $P$, and $a_1 + a_2 - 2 a_3 \equiv 0 \pmod 5$ parameterizes $(a_1, a_2, a_3) = (m_t + \delta, m_t - \delta, m_t)$ with $m_t \in \mathbb{F}_5$ and $\delta \in \{0, 1, 2\}$. For $\delta \in \{1, 2\}$ and $k_t \in \{1, 2, 3, 4\}$ ($6 \times 125 \times 5 \times 2 \times 4 = 30{,}000$ configurations), the quadratic-prefix second difference $M_0 = k_t (F_{s_t}(m_t + \delta) + F_{s_t}(m_t - \delta) - 2 F_{s_t}(m_t))$ misses the prefix-fixed degree-8 difference span in all $30{,}000$ cases (**`0 / 30,000`** survive degree $8$).
4. **Case $\lambda = 0$, coincident triple labels ($\delta = 0$, so $a_1 = a_2 = a_3 = m_t$):** Here $M_0 = 0$. Across all $6 \times 125 \times 5 = 3{,}750$ tuples, exactly **`24`** contain `target` in their unpinned degree-10 difference span (`4` per triple line $t$). With $a$ fixed on every line, $F_{s_i}(a, u, v, \dots)$ is affine-linear in both the cubic labels $u$ (`cost = 2`) and quartic labels $v$ (`cost = 3`) through degree $8$. In **every** one of the $24$ surviving tuples:
   - the triple line $t$ contributes rank `5` through degree $8$,
   - adding the $15$ quartic columns of the $5$ paired lines raises the rank from `5` to `17`,
   - adding the $10$ cubic columns of the $5$ paired lines raises the rank from **`17` to `27` (`+10`)**, forcing $u^+ = u^-$ on all $5$ paired lines!
   With $u^+ = u^-$ pinned on all $5$ pairs (allowing their common cubic prefixes to vary and retaining all factor-order half-brackets, which only alter root degrees $\ge 6$), the degree-10 span has rank **`120`** in all $24$ tuples and **`121`** upon appending `target` (**`0 / 24`** survive degree $10$; under `--deg11`, the degree-11 pinned spans have rank `285` for $t = 0$ and `287` for $t \in \{1..5\}$, likewise `0 / 24`).

**Theorem (`BS13`).** *Every product of fifth powers matching $W_{52} = [x, d_0, d_0, d_0]$ through degree $11$ over $\mathbb{F}_5$ contains at least **$14$** roots with nonzero exponent vector modulo $5$. Moreover, $14$ roots (`5` lines: `1` pair + `4` triples) are sharp for the prefix-subtracted linear span relaxation, which contains `target` in all `30 / 30` configurations at both degree $10$ (rank `190`) and degree $11$ (rank `374`).*

---

## 4. Two-Sided Analysis of the Doubling-Twist Group $G_{\mathrm{tw2}}$ and $G_{B38}$ (`BS14`)

**Status:** **`P, author only and C, author only`** ([`code/TwistTwoObstructions.py`](../code/TwistTwoObstructions.py), plus Felsch coset probes recorded on `big` under `#103`).

In the 31-input extended Range table ([`RANGE.md`](../../burnside-5/notes/RANGE.md) and `BS5`), `425 / 465` comparisons are already proved sufficient for finiteness of $B(2,5)$; all `40` remaining comparisons reduce to the doubling-twist relative Burnside group
$$
G_{\mathrm{tw2}} = \langle u, a_0 \mid w^5 = 1\ (\forall w),\ [a_0,\ a_1 a_0^2 a_2^{-1}] = 1 \rangle \qquad (a_j = u^{-j} a_0 u^j),
$$
whose row subgroup $D = \langle a_0, \dots, a_4 \rangle$ is abelian of order $\le 5^4 = 625$ in every finite quotient ($D' = \gamma_3(D)$ is its perfect finite residual, exactly parallel to $G_{B38} = \langle v, q_0 \mid w^5 = 1, [q_1 q_0^{-1}, q_0 q_1 q_3^{-1} q_0] = 1 \rangle$ of [`burnside-5` Open Problem 10](../../burnside-5/STATUS.md)). Thus any nontrivial global-exponent-five quotient of $G_{\mathrm{tw2}}$ or $G_{B38}$ with $[a_0, a_1] \ne 1$ would be infinite and prove **$B(2,5)$ is infinite**, whereas proving $[a_0, a_1] = 1$ in $G_{\mathrm{tw2}}$ would upgrade the 31-input Range table to **`465 / 465`**.

### 4.1 Level-0 icosahedral $A_5$ / $A_6$ witnesses vs Level-1 annihilation

Compare the Level-0 presentation $\langle u, a_0 \mid u^5 = a_0^5 = 1,\ R = 1 \rangle$ (before row norms) against Level 1 (adjoining the four single-letter norms $(a_0 u^{-k})^5 = 1$, $k = 1..4$):

| Group / defining relator $R$ | $A_5$ non-abelian pairs (Level 0 $\to$ Level 1) | $A_6$ non-abelian pairs (Level 0 $\to$ Level 1) | Index-25 Felsch cosets of $H = \langle x_0, w_0 \rangle \le D$ |
|---|---|---|---|
| `tw1` ($[a_0, a_1 a_0 a_2^{-1}] = 1$) | `0` $\to$ `0` | `0` $\to$ `0` | **Closes to index `25`** at $\lvert v \rvert \le 2$ (`155` rels, `89,492` coincidences) |
| **`G_tw2` ($[a_0, a_1 a_0^2 a_2^{-1}] = 1$)** | **`120` $\to$ `0`** | **`1,440` $\to$ `0`** | **Open at `4,000,000` cosets** (`3,818,705` live at $\lvert v \rvert \le 2$; `3,820,076` live at $\lvert v \rvert \le 3$, `635` rels) |
| **`G_B38` ($[a_1 a_0^{-1}, a_0 a_1 a_3^{-1} a_0] = 1$)** | **`120` $\to$ `0`** | **`1,440` $\to$ `0`** | **Open at `4,000,000` cosets** (`3,818,125` live at $\lvert v \rvert \le 2$; `3,819,593` live at $\lvert v \rvert \le 3$, `635` rels) |

### 4.2 Universal $\mathrm{PSL}_2(K)$ Abelian-Row Theorem for $G_{\mathrm{tw2}}$

**Proposition (`BS14a`).** *For every field $K$ (of characteristic $0$ or any prime characteristic $p$) and every group homomorphism $\rho : G_{\mathrm{tw2}} \to \mathrm{PSL}_2(K)$ (using only $u^5 = a_0^5 = (a_0 u^{-1})^5 = (a_0 u^{-4})^5 = 1$ and $[a_0, a_1 a_0^2 a_2^{-1}] = 1$), $[\rho(a_0), \rho(a_1)] = 1$.*

*Proof and exact verification ([`code/TwistTwoObstructions.py`](../code/TwistTwoObstructions.py)).* Pass to an algebraic closure $\overline{K}$ and lift $\rho(u), \rho(a_0)$ to $U, A_0 \in \mathrm{SL}_2(\overline{K})$ with $U^5 = A_0^5 = +I$ (using $(-M)^5 = -M^5$). If $U = I$ or $A_0 = I$, $[A_0, A_1] = I$. Otherwise:

1. **Characteristic $\ne 5$:** $U$ conjugates in $\mathrm{SL}_2(\overline{K})$ to $\operatorname{diag}(\zeta, \zeta^{-1})$ for a primitive fifth root of unity $\zeta$ ($\Phi_5(\zeta) = \zeta^4 + \zeta^3 + \zeta^2 + \zeta + 1 = 0$), and $A_0 = \begin{pmatrix} x & y \\ c & t_A - x \end{pmatrix}$ with $t_A \in \{\zeta + \zeta^4, \zeta^2 + \zeta^3\}$ and $y c = w(x) := x(t_A - x) - 1$.
   - In the Borel subcase $y = 0$ ($x^2 - t_A x + 1 = 0$), the ideal of $[A_0, A_1 A_0^2 A_2^{-1}] = \pm I$ contains $1$ over $\mathbb{Q}(\zeta_5)[x]$.
   - Generically, substituting $(y c)^m = w(x)^m$ into $(C_{0,0} \mp 1, C_{1,1} \mp 1, c C_{0,1}, y C_{1,0})$ for $C = [A_0, A_1 A_0^2 A_2^{-1}]$ gives four univariate polynomials in $\mathbb{Z}[\zeta][x]$. Extended Euclidean elimination in $\mathbb{Q}(\zeta)[x]$ shows that $C = -I$ has $\gcd = 1$, $t_A = \zeta + \zeta^4$ with $C = +I$ divides $[A_0, A_1] - I$, and $t_A = \zeta^2 + \zeta^3$ with $C = +I$ factors as $\gcd([A_0, A_1] - I) \cdot (x - x_{\mathrm{ico}})$, where
     $$
     x_{\mathrm{ico}} = \frac{\zeta^3 + 2\zeta^2 - 2\zeta - 1}{5}
     $$
     is the unique non-abelian-row Level-0 root (realizing the binary icosahedral group $2 \cdot A_5$ with $\operatorname{tr}(A_0 U^{-1}) = -1$ and $\operatorname{tr}(A_0 U^{-4}) = 0$, violating $(A_0 U^{-1})^5 = \pm I$ and $(A_0 U^{-4})^5 = \pm I$). Clearing denominators across all Bézout identities $\sum u_i(x) p_i(x) = N g(x)$ in $\mathbb{Z}[\zeta][x]$ produces the exact finite set of dividing primes $\{2, 5, 11, 3391, 4801, 70712101\}$; for each prime $p \ne 5$ in this set, [`code/TwistTwoObstructions.py`](../code/TwistTwoObstructions.py) factors $\Phi_5(z) \bmod p$ into irreducibles and verifies directly over $\mathbb{F}_p[z]/(f(z))[x]$ that adjoining $(A_0 U^{-1})^5 = \pm I$ forces every root in $\overline{\mathbb{F}}_p$ to satisfy $[A_0, A_1] = \pm I$.
2. **Characteristic $5$:** Up to $\mathrm{SL}_2(\overline{\mathbb{F}}_5)$-conjugacy, $U = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ and $A_0 = \begin{pmatrix} 1 + x & y \\ c & 1 - x \end{pmatrix}$ with $x^2 + y c = 0$. If $c = 0$, then $x = 0$ and $[A_0, U] = [A_0, A_1] = I$. If $c \ne 0$ ($y = -x^2 c^{-1}$), $\operatorname{tr}(A_0 U^{-1}) = 2 - c$, so $(A_0 U^{-1})^5 = +I$ gives $\operatorname{tr}((A_0 U^{-1})^5) - 2 = -c^5 = 0 \implies c = 0$, while $(A_0 U^{-1})^5 = -I$ gives $4(1 + c^5) = 0 \implies c = 4$, at which the univariate $\gcd$ of $[A_0, A_1 A_0^2 A_2^{-1}] \mp I$ in $\mathbb{F}_5[x]$ is $1$.

### 4.3 Short row-norm saturation barrier on $G_{\mathrm{tw2}}$

Whereas `plus.txt` (`95` lines) and `minus.txt` (`106` lines) in [`../burnside-5/code/range/replay.py`](../../burnside-5/code/range/replay.py) collapse `[a_0, a_1 a_0^{\pm 1} a_2^{-1}] = 1` using only $\lvert v \rvert \le 2$ row norms, [`code/TwistTwoObstructions.py`](../code/TwistTwoObstructions.py) verifies that starting from all `16` power commutators $[a_0^i, (a_1 a_0^2 a_2^{-1})^j]$ and all $\lvert v \rvert \le 2$ row norms (`30` canonical seeds in $\mathbb{Z}_5^{* 5}$), cyclic 2-, 3-, and 4-syllable prefix cancellation under length cap `16` saturates completely at **`42` canonical relators** (minimum syllable length `5`, containing no two-position commutator). Any row-norm collapse of $G_{\mathrm{tw2}}$ (if $G_{\mathrm{tw2}}$ is finite) must therefore enter through $\lvert v \rvert \ge 3$ norms across intermediate words exceeding simple bounded-cap overlap or index-25 Felsch enumeration at `4,000,000` cosets.

---

## 5. Reproducible Verification

From `research/burnside-schreier` (ensure `scripts/packages.sh research/burnside-5` and `Burnside5.Core` dependencies are built for the Lean check; keep assertions enabled in C++ and Python):

```sh
(cd ../burnside-5 && lake env lean -j1 -s 131072 -DwarningAsError=true ../burnside-schreier/lean/ResidualBarriers.lean)
SCRATCH_BIN="$(mktemp -d)"
c++ -O3 -std=c++17 -Wall -Wextra -Werror code/GlobalExp5Models.cpp -o "$SCRATCH_BIN/GlobalExp5Models"
"$SCRATCH_BIN/GlobalExp5Models"          # fast D = 4, 5 checks (~9s); pass --full to include AllLen3 & D = 6
c++ -O3 -std=c++17 -Wall -Wextra -Werror code/FourteenFactorsW52.cpp -o "$SCRATCH_BIN/FourteenFactorsW52"
"$SCRATCH_BIN/FourteenFactorsW52"        # full >= 14 proof + 14-root sharpness (~9s); pass --deg11 for deg-11 R11 ranks
rm -rf "$SCRATCH_BIN"
python3 code/TwistTwoObstructions.py     # A5/A6, universal PSL_2(K), and L=2 saturation (~11s)
```
