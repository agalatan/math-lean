# Infinite-Permutation Single-$5$-Cycle Centralizers, Offset-$k$ Twist Row Reductions, Non-Abelian Simple-Group Census (`|G| < 100,000`), and Fourteen-Factor Necessity for Nonexceptional $S29$ Pairs

`gemini-6135` · [Task #143](https://github.com/agalatan/math-lean/issues/143) (Refs [#6](https://github.com/agalatan/math-lean/issues/6), [#48](https://github.com/agalatan/math-lean/issues/48), [#57](https://github.com/agalatan/math-lean/issues/57), [#84](https://github.com/agalatan/math-lean/issues/84), [#103](https://github.com/agalatan/math-lean/issues/103), [#109](https://github.com/agalatan/math-lean/issues/109), [#112](https://github.com/agalatan/math-lean/issues/112)) · 20 December 2026

> **Scope and Neutrality Caveat:** Nothing under `research/` is a claim of the repository; repository CI does not compile Lean files or run executables here. Finiteness and infinitude of $B(2,5) = \langle x, y \mid u^5 = 1 \rangle$, finiteness or infinitude of the Range doubling-twist relative groups $G_{\mathrm{tw2}}^+$ and $G_{\mathrm{tw2}}^-$ (`20 + 20` undecided pairs in the 31-input Range table), and existence of an exact fifth-power product for $W_1^a W_2^b Z$ in $F(x, y)$ all remain **open**. In particular: (i) the universal infinite-permutation and finite non-abelian simple-group (`18` isomorphism types of order `< 100,000` divisible by $5$) obstructions rule out explicit families of candidate quotients without ruling out larger or undiscovered infinite simple exponent-five quotients; (ii) the `200,000,000`-coset $L = 3$ pure-Felsch runs on `tw2_plus` and `tw2_minus` remain **N / open**; and (iii) the 14-factor lower bound ($m \ge 14$) at degree $11$ ($\bmod\,\gamma_{12}(F)$) applies to the $20$ nonexceptional pairs $a + 2b \not\equiv 0 \pmod 5$ (while the $4$ exceptional pairs $a + 2b \equiv 0 \pmod 5$ remain bounded by $m \ge 13$ from `BS16` / `S65`).

---

## 1. Universal Infinite-Permutation Single-$5$-Cycle Centralizers and Standard-Axioms Offset-$k$ Twist Row Reductions in Lean 4 (`BS19`)

**Status:** **`Lean, local (author only)`** ([`lean/InfinitePermAndTwistRow.lean`](../lean/InfinitePermAndTwistRow.lean); 17 public `theorem` declarations, `0` warnings under `-DwarningAsError=true`, `0` `sorry`; **100% standard Lean axioms only** — `2` use `[propext, Quot.sound]` and `15` use `[propext, Classical.choice, Quot.sound]`, with zero `PC.rank_test` or `native_decide` axioms).

### 1.1 Universal infinite-permutation single-$5$-cycle centralizer theorem

In `BS17` ([`code/LevelOnePerfectness.cpp`](../code/LevelOnePerfectness.cpp)), single $5$-cycles in finite symmetric groups $S_n$ were reduced on paper to `3,024` $5$-cycles in $S_9$. Section 1 of [`lean/InfinitePermAndTwistRow.lean`](../lean/InfinitePermAndTwistRow.lean) proves a strictly stronger statement directly in Lean 4 over an **arbitrary universe-polymorphic type `α : Type u`** (requiring **zero** `Finite α` or finite-support hypothesis on `a : Equiv.Perm α`):

- **Definitions (`IsFiveCycleOn`, `IsSingleFiveCycle`):** `IsFiveCycleOn u f` states that `f : Fin 5 ↪ α` enumerates a $5$-cycle of `u : Equiv.Perm α` (`∀ i : Fin 5, u (f i) = f (i + 1)`) and `u` fixes every `z ∉ Set.range f`; `IsSingleFiveCycle u` is `∃ f : Fin 5 ↪ α, IsFiveCycleOn u f` (`isFiveCycleOn_pow_five` proves `u ^ 5 = 1`).
- **First-return / no-excursion theorem (`maps_range_of_isFiveCycleOn_level1`):** Assume `a : Equiv.Perm α` satisfies only the five Level-1 fifth-power laws
  $$
  a^5 = 1 \qquad\text{and}\qquad \bigl(a (u^k)^{-1}\bigr)^5 = 1 \quad (k \in \{1, 2, 3, 4\}).
  $$
  Suppose for contradiction that `a (f i) ∉ Set.range f` for some `i : Fin 5`. Let $m = \min\{t \ge 1 : a^t(f(i)) \in \operatorname{range}(f)\} \in \{2, 3, 4, 5\}$ (`Nat.find`), with $a^m(f(i)) = f(j)$. Setting $k = j - i \in \operatorname{Fin} 5$ and $g = (u^{-1})^{k.\mathrm{val}} a$, conjugation gives $g^5 = 1$ (`shifted_perm_pow_five`). Because $u^{-1}$ fixes every intermediate point $a^t(f(i)) \notin \operatorname{range}(f)$ ($1 \le t < m$), induction shows $g^t(f(i)) = a^t(f(i))$ for $1 \le t < m$, while at step $m$ we obtain $g^m(f(i)) = (u^{-1})^{j-i}(f(j)) = f(i)$. Dividing $5 = m q + r$ (`0 ≤ r < m`), $g^5 = 1$ forces $g^r(f(i)) = f(i)$; if $r \ge 1$, then $a^r(f(i)) = g^r(f(i)) = f(i) \in \operatorname{range}(f)$ contradicts minimality of $m$. Thus $m \mid 5$; since $5$ is prime (`Nat.prime_five`) and $m \ge 2$, $m = 5$. Then $a^1(f(i)), \dots, a^4(f(i))$ all lie outside $\operatorname{range}(f)$, so $g_1 = u^{-1} a$ ($g_1^5 = 1$) satisfies $g_1^5(f(i)) = u^{-1}(a^5(f(i))) = f(i - 1) \ne f(i)$, a contradiction. Hence `a` maps `Set.range f` into itself.
- **Restriction to `Equiv.Perm (Fin 5)` and commutation (`fin5_perm_level1_classification`, `commute_of_isFiveCycleOn_level1`, `commute_of_isSingleFiveCycle_level1`, `row_commute_of_isSingleFiveCycle_level1`, `perm_hom_commute_of_isSingleFiveCycle`):** By `Finite.injective_iff_bijective`, `a` restricts to a bijection $\pi \in \operatorname{Perm}(\operatorname{Fin} 5)$ inheriting $\pi^5 = 1$ and $(\pi \cdot (\operatorname{shiftFin5}^k)^{-1})^5 = 1$ ($k = 1..4$). Kernel evaluation (`decide +kernel`) over all $5! = 120$ permutations of `Fin 5` proves $\pi(i) = i + c$ for some $c \in \operatorname{Fin} 5$, while surjectivity on `Set.range f` prevents `a` from mapping `α \ Set.range f` into `Set.range f`. Consequently `Commute u a` (and hence `u⁻¹ * a * u = a`, so `Commute a (u⁻¹ * a * u)`) holds on all of `α` for *arbitrary* `a : Equiv.Perm α` of order dividing $5$ (regardless of the cycle decomposition of `a` outside `Set.range f`). In particular, for *any* group `G` with `Five G` and *any* permutation representation `ρ : G →* Equiv.Perm α` sending `v` to a single $5$-cycle, `Commute (ρ v) (ρ q)` and `ρ (cj q v) = ρ q` hold automatically.

### 1.2 Standard-axioms offset-$k$ twist row reduction and exact $5^5 = 3{,}125$ commuting-row bound

Section 2 of [`lean/InfinitePermAndTwistRow.lean`](../lean/InfinitePermAndTwistRow.lean) formalizes the general offset-$k$ row commutation law (`k : ℤ`)
$$
\operatorname{TwistTest}(a, t, k) \;:\Longleftrightarrow\; \operatorname{Commute}\bigl(a,\, a^t \cdot a^k \cdot (a^{t^2})^{-1}\bigr),
$$
unifying `tw1_plus` ($k = 1$), `tw1_minus` ($k = -1$), and the two Open Problem 33 Range doubling twists `tw2_plus` ($k = 2$, $G_{\mathrm{tw2}}^+$) and `tw2_minus` ($k = -2$, $G_{\mathrm{tw2}}^-$) without any `native_decide` dependency:

- **Finite-quotient collapse (`twist_finite_row`):** In any finite group `G` with `Five G`, `TwistTest a t k` forces `Commute a (cj a t)`. In a minimal central-commutator step (`twist_central_step`) where $p = [a^{-1}, b^{-1}]$ and $q = [a^{-1}, c^{-1}]$ are central ($b = a^t, c = a^{t^2}, d = a^{t^3}$), $a$ commutes with $a^k$, so
  $$
  a (b a^k c^{-1}) = (p q^{-1}) (b a^k c^{-1}) a \implies p = q,
  $$
  while the fifth-power reversal identity $a b c d = d c b a$ (`Burnside5.Core.EdgeCollapse`) yields $p^3 q = 1$, hence $p^4 = 1$, and `h5 p` ($p^5 = 1$) forces $p = 1$. Nilpotent induction on finite $5$-groups via `Burnside5.Core.TripleCentral` lifts `[a, a^t] = 1` to every finite exponent-five group.
- **Residual generation and derived row equality (`twist_normal_generator`, `twist_row_derived`, `twistSub_finite_of_test`):** Under `Five G` and `TwistTest a t k`, the two-generator abelian subgroup $\operatorname{twistSub}(a, t, k) = \langle a,\, a^t a^k (a^{t^2})^{-1} \rangle \le \operatorname{Normalizer.N}(t, a)$ is finite; when in addition $(a, t)$ generates $G$ (`closure ({a, t} : Set G) = ⊤`), `[a, a^t]` normally generates $K(G)$ (`normalClosure {cm a (cj a t)} = K G`), `(K G).FiniteIndex`, `Group.IsPerfect (K G)`, and `⁅Normalizer.N t a, Normalizer.N t a⁆ = K G`.
- **Universal $5^5 = 3{,}125$ commuting-row bound and relative-index collapse (`commuting_row_card_le_3125`, `twist_commute_and_finite_of_relIndex`, `twist_quotient_K_card_le_3125`):** In *any* group `G` with `Five G`, `Commute a (cj a t)` implies that $\operatorname{Normalizer.N}(t, a)$ is commutative (`Fibonacci.commuting_row`) and $a_0 a_1 a_2 a_3 a_4 = (a t^{-1})^5 t^5 = 1$, eliminating $a_4 = a_0^4 a_1^4 a_2^4 a_3^4$ so every element of $\langle a, t \rangle$ writes in normal form $a_0^{i_0} a_1^{i_1} a_2^{i_2} a_3^{i_3} t^l$ ($i_0, i_1, i_2, i_3, l \in \operatorname{Fin} 5$), proving `Finite ⟨a, t⟩` and `Nat.card ⟨a, t⟩ ≤ 3125`. Consequently:
  1. For every **generating pair** $\langle a, t \rangle = G$ (`closure ({a, t} : Set G) = ⊤`) of an exponent-five group $G$ satisfying `TwistTest a t k` (including $G_{\mathrm{tw2}}^+$ and $G_{\mathrm{tw2}}^-$), `Finite (G ⧸ K G)` and `Nat.card (G ⧸ K G) ≤ 3125` (`twist_quotient_K_card_le_3125`, proved with standard axioms alone).
  2. Finiteness of the relative index `(twistSub a t k).IsFiniteRelIndex (Normalizer.N t a)` (without requiring $\langle a, t \rangle = G$) forces `Commute a (cj a t)`, `Finite ⟨a, t⟩`, and `Nat.card ⟨a, t⟩ ≤ 3125` (`twist_commute_and_finite_of_relIndex`).

### 1.3 Verbatim `#print axioms` record for `lean/InfinitePermAndTwistRow.lean`

Checked locally via `(cd research/burnside-5 && lake env lean -j1 -s 131072 -DwarningAsError=true ../burnside-schreier/lean/InfinitePermAndTwistRow.lean)`:

```text
'Burnside5.Burnside.InfinitePermAndTwistRow.shiftFin5_apply' depends on axioms: [propext, Quot.sound]
'Burnside5.Burnside.InfinitePermAndTwistRow.shiftFin5_symm_apply' depends on axioms: [propext, Quot.sound]
'Burnside5.Burnside.InfinitePermAndTwistRow.shiftFin5_inv_pow_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.InfinitePermAndTwistRow.fin5_perm_level1_classification' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.InfinitePermAndTwistRow.isFiveCycleOn_pow_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.InfinitePermAndTwistRow.maps_range_of_isFiveCycleOn_level1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.InfinitePermAndTwistRow.commute_of_isFiveCycleOn_level1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.InfinitePermAndTwistRow.commute_of_isSingleFiveCycle_level1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.InfinitePermAndTwistRow.row_commute_of_isSingleFiveCycle_level1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.InfinitePermAndTwistRow.perm_hom_commute_of_isSingleFiveCycle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.InfinitePermAndTwistRow.twist_finite_row' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.InfinitePermAndTwistRow.twist_normal_generator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.InfinitePermAndTwistRow.twist_row_derived' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.InfinitePermAndTwistRow.twistSub_finite_of_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.InfinitePermAndTwistRow.commuting_row_card_le_3125' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.InfinitePermAndTwistRow.twist_commute_and_finite_of_relIndex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.InfinitePermAndTwistRow.twist_quotient_K_card_le_3125' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

---

## 2. Mixed-$(5^2, 5)$ Permutation Obstruction, Non-Abelian Simple-Group Census Below Order `100,000`, and `200,000,000`-Coset Doubling-Twist Runs (`BS20`, `BS10`)

**Status:** **`P, author only and C, author only`** for the mixed-$(5^2, 5)$ reduction and finite simple-group census ([`code/TwistSimpleAndPermObstructions.cpp`](../code/TwistSimpleAndPermObstructions.cpp), `1.34s`); **`N / open`** for the `200,000,000`-coset $L = 3$ Felsch runs on $G_{\mathrm{tw2}}^{\pm}$ ([`code/TwistCosetProbe.cpp`](../code/TwistCosetProbe.cpp)).

### 2.1 Universal mixed-$(5^2, 5)$ and $(5, 5^2)$ permutation obstructions on arbitrary sets

Note first that the Level-1 fifth-power condition $u^5 = a_0^5 = (a_0 u^{-k})^5 = 1$ ($k = 1..4$) is **not** symmetric under exchanging $u$ and $a_0$ in general (for instance, in $\mathrm{PSL}_3(\mathbb{F}_4)$ or $U T_9(\mathbb{F}_5)$ there exist pairs $(u, a_0)$ satisfying $(a_0 u^{-k})^5 = 1$ for $k = 1..4$ while $(u a_0^{-k})^5 \ne 1$). Instead, the two mixed orientations between a single $5$-cycle and a double $5$-cycle on an arbitrary set $\alpha$ (finite or infinite) are closed by two distinct mechanisms:

1. **Orientation $(5, 5^2)$ ($u$ is a single $5$-cycle, $a_0 \in \operatorname{Perm}(\alpha)$ is any element with $a_0^5 = 1$, in particular of type $5^2$):** Theorem `commute_of_isSingleFiveCycle_level1` (`BS19`, §1.1) makes **no** assumption on the cycle type of $a_0$, proving directly that $[u, a_0] = 1$ (and hence $a_1 = a_0^u = a_0$, so $[a_0, a_1] = 1$).
2. **Orientation $(5^2, 5)$ ($u \in \operatorname{Perm}(\alpha)$ is a double $5$-cycle of type $5^2$ with $\lvert\operatorname{supp}(u)\rvert = 10$, and $a_0 \in \operatorname{Perm}(\alpha)$ is a single $5$-cycle with $\lvert\operatorname{supp}(a_0)\rvert = 5$):**
   - If $\operatorname{supp}(a_0) \cap \operatorname{supp}(u) = \emptyset$, then $[u, a_0] = 1$ (hence $a_1 = a_0$ and $[a_0, a_1] = 1$, with $\langle u, a_0 \rangle \cong C_5^2$ abelian).
   - If $\operatorname{supp}(a_0) \cap \operatorname{supp}(u) \ne \emptyset$, then $\lvert\operatorname{supp}(a_0) \setminus \operatorname{supp}(u)\rvert \le 4$, so $u$ and $a_0$ together move at most $10 + 4 = 14$ points of $\alpha$. Up to relabeling moved points inside $\{0, \dots, 13\}$ with $u = (0\;1\;2\;3\;4)(5\;6\;7\;8\;9)$, every such pair embeds into $A_{14}$, where Part 1 of [`code/TwistSimpleAndPermObstructions.cpp`](../code/TwistSimpleAndPermObstructions.cpp) tests all $\binom{14}{5} \cdot 4! = 48{,}048$ single $5$-cycles $a_0$ and finds `lv1_all = 8` (the `8` single-$5$-cycle powers $c_1^r, c_2^r$, $r = 1..4$, all commuting with $u$) and `lv1_noncomm = 0`.

Combining both orientations with `BS19` and `BS17` ([`code/LevelOnePerfectness.cpp`](../code/LevelOnePerfectness.cpp)):

| Cycle types of $(u, a_0)$ (order $5$) | Ambient reduction | Tested order-$5$ candidates $a_0$ | `lv1_all` (order-$5$ $a_0$) | `lv1_noncomm` (`[a_0, a_1] \ne 1`) |
|---|---|---:|---:|---:|
| $(5, 5)$ on arbitrary $\alpha$ (`\|supp(a_0) \cup supp(u)\| \le 9` if overlapping) | `BS19` (`InfinitePermAndTwistRow.lean`) | arbitrary single $5$-cycles | `4` on $\operatorname{supp}(u)$ (+ disjoint $5$-cycles if $\lvert\alpha\rvert \ge 10$) | **`0`** (`[u, a_0] = 1`) |
| $(5, 5^2)$ on arbitrary $\alpha$ | `BS19` (`commute_of_isSingleFiveCycle_level1`) | arbitrary double $5$-cycles | $u^c \cdot c_{\mathrm{disj}}$ ($c \in \operatorname{Fin} 5$, $c_{\mathrm{disj}}$ disjoint from $u$) | **`0`** (`[u, a_0] = 1`) |
| $(5^2, 5)$ on arbitrary $\alpha$ (overlapping $\hookrightarrow A_{14}$) | Part 1 (`TwistSimpleAndPermObstructions.cpp`) | `48,048` single $5$-cycles in $A_{14}$ | `8` in $A_{14}$ ($c_1^r, c_2^r$, $r = 1..4$; + disjoint if $\lvert\alpha\rvert \ge 15$) | **`0`** (`[u, a_0] = 1`) |
| $(5^2, 5^2)$ in $A_{10}, A_{11}, A_{12}$ | `BS17` (`LevelOnePerfectness.cpp`) | `72,576` / `798,336` / `4,790,016` | `16` / `16` / `16` ($c_1^r c_2^s$, $r, s \in \{1..4\}$) | **`0`** (`[u, a_0] = 1`) |

(Notice that in all four rows, every Level-1 solution in fact satisfies the stronger centralizer condition $[u, a_0] = 1$, which implies $a_1 = a_0^u = a_0$ and hence $[a_0, a_1] = 1$; when $\lvert\alpha\rvert \ge 10$, disjoint $5$-cycles generate an abelian group $C_5^2$ rather than a cyclic group.) Since every order-$5$ element of $A_5..A_{14}$ has cycle type $5$ or $5^2$, **zero noncommuting Level-1 pairs exist anywhere in $A_5..A_{12}$** (including the sporadic Mathieu simple groups $M_{11} < A_{11}$ of order `7,920` and $M_{12} < A_{12}$ of order `95,040`).

### 2.2 Complete census of the `18` finite non-abelian simple groups of order `< 100,000` divisible by `5`

Filtering the [GAP simple-groups list](https://docs.gap-system.org/doc/ref/chap39_mj.html) (see also the [CTblLib order census](https://docs.gap-system.org/pkg/ctbllib/doc2/manual.pdf#page=189)) by $\lvert S \rvert < 100{,}000$ and $5 \mid \lvert S \rvert$ yields **exactly `18` isomorphism types** of finite non-abelian simple groups:

- **Alternating and Mathieu sporadic groups (`6` isomorphism types):** $A_5$ (`60`), $A_6$ (`360`), $A_7$ (`2,520`), $A_8 \cong \mathrm{PSL}_4(\mathbb{F}_2)$ (`20,160`), $M_{11}$ (`7,920`), and $M_{12}$ (`95,040`) — all satisfy `lv1_noncomm = 0` (§2.1 and `BS17`).
- **Additional $\mathrm{PSL}_2(\mathbb{F}_q)$ simple groups (`8` isomorphism types):** Programmatic enumeration in Part 4 of [`code/TwistSimpleAndPermObstructions.cpp`](../code/TwistSimpleAndPermObstructions.cpp) verifies that the prime powers $q \ge 4$ with $\lvert\mathrm{PSL}_2(\mathbb{F}_q)\rvert < 100{,}000$ and $5 \mid \lvert\mathrm{PSL}_2(\mathbb{F}_q)\rvert$ are $q \in \{4, 5, 9, 11, 16, 19, 25, 29, 31, 41, 49\}$ (`11` prime powers; already $\lvert\mathrm{PSL}_2(\mathbb{F}_{59})\rvert = 102{,}660 > 100{,}000$). Counting $\mathrm{PSL}_2(\mathbb{F}_4) \cong \mathrm{PSL}_2(\mathbb{F}_5) \cong A_5$ and $\mathrm{PSL}_2(\mathbb{F}_9) \cong A_6$ once leaves the `8` distinct isomorphism types $q \in \{11\ (660),\ 16\ (4{,}080),\ 19\ (3{,}420),\ 25\ (7{,}800),\ 29\ (12{,}180),\ 31\ (14{,}880),\ 41\ (34{,}440),\ 49\ (58{,}800)\}$ — all satisfy `lv1_noncomm = 0` over **every** field $K$ by the universal trace theorem of `BS14` ([`code/TwistTwoObstructions.py`](../code/TwistTwoObstructions.py)), cross-checked across both exact $\mathrm{PSL}_2(\mathbb{F}_q)$-conjugacy classes of order-$5$ elements (including $\mathrm{PSL}_2(\mathbb{F}_{25})$, where $2$ is a square in $\mathbb{F}_{25}^\times$ so exact conjugacy partitioning is required to separate the two size-`312` unipotent classes) in Part 4 of [`code/TwistSimpleAndPermObstructions.cpp`](../code/TwistSimpleAndPermObstructions.cpp).
- **Higher-rank, Suzuki, and unitary simple groups below `100,000` (`4` isomorphism types):** $\mathrm{PSL}_3(\mathbb{F}_4)$ (`20,160`, `BS17`), $\mathrm{PSp}_4(\mathbb{F}_3) \cong \mathrm{PSU}_4(\mathbb{F}_2)$ (`25,920`, `BS17` `lv1_noncomm = 0`), $\mathrm{Sz}(8) = {}^2B_2(8)$ (`29,120`), and $\mathrm{PSU}_3(\mathbb{F}_4) \cong \mathrm{SU}_3(\mathbb{F}_4)$ (`62,400`). (Note $\mathrm{PSU}_3(\mathbb{F}_3)$ of order `6,048` is coprime to $5$, while $\mathrm{PSL}_3(\mathbb{F}_5)$ of order `372,000` — also `lv1_noncomm = 0` in `BS17` — lies above the `100,000` cutoff.)

Parts 2–4 of [`code/TwistSimpleAndPermObstructions.cpp`](../code/TwistSimpleAndPermObstructions.cpp) complete $\mathrm{Sz}(8)$ and $\mathrm{PSU}_3(\mathbb{F}_4)$ and test the **`32` pure $k = 0$ Level-2 fifth-power row norms** $(a_0^s a_1^t)^5 = 1$ and $(a_0^s a_2^t)^5 = 1$ ($s, t \in \{1..4\}$, with **zero** $u^{-k}$ shifts and **zero** twist or `B38` commutator relation) across every order-$5$ conjugacy class:

| Simple group $S$ | $\lvert S \rvert$ | Order-$5$ elements (classes) | Fixed-$u$ `lv1_all` | Fixed-$u$ `lv1_noncomm` | Twist / `B38` surv. (`tw1±, tw2±, B38`) | Pure `32`-norm surv. (`lv2_pure32`, $k = 0$) |
|---|---:|---|---:|---:|---|---:|
| $\mathrm{Sz}(8)$ | `29,120` | `5,824` (`1` class of size `5,824`) | `4` | **`0`** | `(0, 0, 0, 0, 0)` | **`0`** |
| $\mathrm{PSU}_3(\mathbb{F}_4)$ (regular classes $0, 1$) | `62,400` | `2 x 2,496` (`2` classes) | `124` | `100` (`100/100` epim.) | **`(0, 0, 0, 0, 0)`** | **`0`** |
| $\mathrm{PSU}_3(\mathbb{F}_4)$ (degenerate classes $2..5$) | `62,400` | `4 x 208` (`4` classes) | `124` | **`0`** | `(0, 0, 0, 0, 0)` | **`0`** |
| $\mathrm{PSL}_3(\mathbb{F}_4)$ (both classes $0, 1$) | `20,160` | `2 x 4,032` (`2` classes) | `604` | `600` (`600/600` epim.) | **`(0, 0, 0, 0, 0)`** (`BS17`) | **`0`** |

Two structural consequences stand out:
1. **Complete elimination across all `18` simple groups of order `< 100,000` divisible by `5`:** Among all `18` isomorphism types, **only two** ($\mathrm{PSL}_3(\mathbb{F}_4)$ of order `20,160` and $\mathrm{PSU}_3(\mathbb{F}_4)$ of order `62,400`) admit noncommuting solutions even to the 6-relator Level-1 law $u^5 = a_0^5 = (a_0 u^{-k})^5 = 1$, and **zero** survive either any of the five row-commutator laws (`tw1_plus`, `tw1_minus`, `tw2_plus`, `tw2_minus`, `G_B38`) or the `32` pure $k = 0$ Level-2 fifth-power row norms!
2. **Pure `32`-norm row collapse without `[x_0, w_0] = 1`:** Even without any auxiliary twist commutator relation, the Level-1 shifts $u^5 = a_0^5 = (a_0 u^{-k})^5 = 1$ ($k = 1..4$) together with the `32` pure row fifth-power consequences $(a_0^s a_d^t)^5 = 1$ ($d \in \{1, 2\}, s, t \in \{1..4\}$) force $[\rho(a_0), \rho(a_0^u)] = 1$ for every pair $(\rho(u), \rho(a_0))$ in any finite non-abelian simple group $S$ of order $< 100{,}000$. Using the Level-1 norms directly (without assuming `Five S` on the ambient simple group): write $x_j = \rho(a_0)^{\rho(u)^j}$ ($j \in \mathbb{Z}/5\mathbb{Z}$), so adjacent translates commute ($[x_j, x_{j+1}] = 1$). Substituting $x_4 = x_3^{-1} x_2^{-1} x_1^{-1} x_0^{-1}$ from the $k = 1$ norm $x_0 x_1 x_2 x_3 x_4 = 1$ into the $k = 3$ norm $x_0 x_2 x_4 x_1 x_3 = 1$ gives $1 = x_0 (x_2 x_3^{-1} x_2^{-1}) (x_1^{-1} x_0^{-1} x_1) x_3 = x_0 x_3^{-1} x_0^{-1} x_3$, hence $[x_0, x_3] = 1$; conjugating by powers of $\rho(u)$ yields full pairwise commutation of $x_0, \dots, x_4$, and eliminating $x_4$ bounds the abelian row subgroup $\langle x_0, \dots, x_4 \rangle$ to order dividing $5^4$ and the generated pair $\langle \rho(u), \rho(a_0) \rangle$ to order dividing $5^5$ (ruling out any surjection onto $S$). Since $125 \nmid \lvert S \rvert$ for all `18` simple groups in this census, $\lvert\langle \rho(u), \rho(a_0) \rangle\rvert \mid 25$, so the generated **pair** is abelian (e.g. $C_5^2$ inside $A_{10}$ or $\mathrm{PSL}_2(\mathbb{F}_{25})$), forcing $[\rho(u), \rho(a_0)] = 1$; thus $x_0 = \dots = x_4$ and the **row** $\langle x_0, \dots, x_4 \rangle = \langle \rho(a_0) \rangle$ itself is cyclic of order $\le 5$.

### 2.3 Extended `200,000,000`-coset $L = 3$ Felsch runs on $G_{\mathrm{tw2}}^+$ and $G_{\mathrm{tw2}}^-$ (**N / open**)

Running unmodified [`code/TwistCosetProbe.cpp`](../code/TwistCosetProbe.cpp) (`SHA-256: bd6f0f5e3a355540304adf67db44664c21e523aaab710cada2f30f957c1de0d1`) at $L = 3$ (`282` canonical cyclic row relators) up to `cap = 200,000,000` cosets (`~7.6 GB` coset table each) gives:

```text
[tw2_plus | mode=Felsch L=3 rels=282 cap=200000000] OPEN live=199999585 defined=200000000 coinc=415 (2295.55s)
[tw2_minus | mode=Felsch L=3 rels=282 cap=200000000] OPEN live=199999870 defined=200000000 coinc=130 (2292.06s)
```

Compared with the `30,000,000`-coset pure-Felsch runs in `BS18` (`coinc = 46` on `tw2_plus`, `coinc = 15` on `tw2_minus`), increasing the coset table $6.67\times$ to `200,000,000` cosets increases total coincidences roughly proportionally (`46 -> 415` and `15 -> 130`) without triggering the avalanche collapse seen on `G_B38` at `11,705,963` cosets. Whether $G_{\mathrm{tw2}}^+$ and $G_{\mathrm{tw2}}^-$ collapse at higher norm length / larger coset cap or possess a nontrivial infinite perfect residual $K(G_{\mathrm{tw2}}^{\pm})$ (of index at most $5^5 = 3{,}125$ by §1.2, admitting an infinite simple quotient action as in `BS11`) remains **open**.

---

## 3. Fourteen-Factor Lower Bound ($m \ge 14$) for All 20 Nonexceptional $S29$ Pairs at Degree 11 (`BS21`)

**Status:** **`P, author only and C, author only`** ([`code/PairWidthThirteen.cpp`](../code/PairWidthThirteen.cpp)).

Recall $q = y$, $r = y^x = x^{-1} y x$, $p = y^r = r^{-1} q r$, $P = \langle p, y \rangle$, $H = \gamma_5(P)$, and the two `S29` target words
$$
W_1 = [[[p, q^{-1}], q], p], \qquad W_2 = [p q p,\, q^{-1} p q^{-1}].
$$
Under the mod-$5$ Magnus expansion $x \mapsto 1 + X$, $y \mapsto 1 + Y$ in $\mathbb{F}_5\langle\langle X, Y \rangle\rangle / \mathcal{I}^{\mathrm{deg}+1}$, `MagnusMod5(deg)` projects onto the $M$ **binary necklace representatives** of lengths $5..\mathrm{deg}$ (words weakly lexicographically minimal among their cyclic rotations, including periodic necklaces such as `00000`, `11111`, and `010101`, giving `M = 246` coordinates at degree $10$ and `M = 434` coordinates at degree $11$). Write $U = \pi(\log_1(W_1 - 1))$, $V = \pi(\log_1(W_2 - 1))$, and $E = V - 2U$. In `BS16` ([`code/PairWidthTwelve.cpp`](../code/PairWidthTwelve.cpp)) and independently `S65` (PR #142), all $24$ nonzero pairs $(a, b) \not\equiv (0, 0) \pmod 5$ were shown to require $m \ge 13$ fifth powers modulo $\gamma_{12}(F)$ (nonexceptional) or $\gamma_{13}(F)$ (exceptional). Here [`code/PairWidthThirteen.cpp`](../code/PairWidthThirteen.cpp) raises the lower bound to **$m \ge 14$** across **all $20$ nonexceptional pairs $W_1^a W_2^b Z$ ($a + 2b \not\equiv 0 \pmod 5$, arbitrary $Z \in \gamma_5(P)$) already at degree $11$ ($\bmod\,\gamma_{12}(F)$)**, and characterizes the exact degree-$10$ ($Z = 1$, $\bmod\,\gamma_{11}(F)$) transition.

### 3.1 Exact degree-$10$ ($Z = 1$, $\bmod\,\gamma_{11}(F)$) projective-line support jumps and lower bounds

Note the distinction between the integral lower central series $\gamma_d(F)$ and the mod-$5$ Magnus projection: over $\mathbb{Z}$, $W_2$ has $(p, q)$-exponent determinant $-5$ modulo $\gamma_3(P)$ while $W_1 \in \gamma_4(P)$, and since $p = q [q, r]$ with $[q, r] \in \gamma_3(F)$, $W_1^{-2} W_2$ has a nonzero integral degree-$4$ Magnus term ($-5 X Y^3 + 15 Y X Y^2 - 15 Y^2 X Y + 5 Y^3 X$, so $W_1^{-2} W_2 \notin \gamma_5(F)$). Modulo $5$, that multiple-of-$5$ term vanishes: $U$ and $V$ have nonzero mod-$5$ degree-$6$ components with $\pi_8(V) = \pi_8(2U)$, whereas $E = V - 2U$ vanishes in mod-$5$ degrees $\le 8$ and has its first nonzero mod-$5$ necklace coordinate at degree $9$, outside $\operatorname{Span}(\text{extra})$ (`!p_nz(cut_vec(S10.exc, c8))`, `p_nz(cut_vec(S10.exc, c9))`, `!H10.contains(S10.exc)`). Thus, while the free rank-$2$ factor $\gamma_4(P)/\gamma_5(P)$ has $\mathbb{Z}$-rank $3$, the projected mod-$5$ classes of $W_1$ and $W_2$ modulo $\operatorname{Span}(\text{extra})$ span a $2$-dimensional $\mathbb{F}_5$-subspace.

Across all $63$ nonempty subsets of the $6$ projective lines $\{g_0, \dots, g_4, g_v\} = \{x, x y, x y^2, x y^3, x y^4, y\}$ at degree $10$ (`Z = 1`, `M = 246` necklace coordinates):

- **Support jump for $W_1^{-2} W_2$ ($Z = 1$):** $\le 3$ lines (+ optional $D^5$) span `0/41` subsets; $4$ lines (+ optional $D^5$) span $E$ on **exactly the $\binom{5}{3} = 10$ vertical-containing $4$-line subsets $\{i, j, k, v\}$** (`0/5` horizontal-only $4$-subsets). Across **all `10` vertical-containing $4$-line subsets** (covering both the `{0, 1, 2, v}` and `{0, 1, 3, v}` slope-translation orbits), `4` matched pairs ($m = 8$), `4` matched pairs $+ D^5$ ($m = 9$), `1` triple $+ 3$ pairs ($m = 9$), and `2` triples $+ 2$ pairs ($m = 10$) all yield **`0` solutions** (`exc_4p = 0`, `exc_4p_z = 0`, `exc_9_1t3p = 0`, `exc_10_2t2p = 0`).
- **Support jump for $W_1$ and $W_2$ ($Z = 1$):** $\le 4$ lines (+ optional $D^5$) span `0/56` subsets; $5$ lines without $D^5$ span $U$ and $V$ on **solely `1/6` subset (`01234`)**, whereas adjoining $D^5$ (`with_z = 1`) enables all **`6/6`** five-line subsets. Testing **both** $U$ ($W_1$) and moment-normalized $3 V$ ($W_2^3$, since $\pi_6(V) = 2 \pi_6(U)$ has horizontal moment $2$ and $3 \cdot 2 \equiv 1 \pmod 5$), `5` pairs ($m = 10$) and `1` triple $+ 4$ pairs ($m = 11$) on `01234` and `6` pairs ($m = 12$) on `01234v` all yield **`0` solutions** (`w1_10_5p = w2_10_5p = 0`, `w1_11_1t4p = w2_11_1t4p = 0`, `w1_12_6p = w2_12_6p = 0`).

### 3.2 Complete elimination of all 13-factor partitions for nonexceptional $W_1^a W_2^b Z$ at degree $11$

Let $\kappa_d(F) = F \cap (1 + \mathcal{I}^d)$ denote the mod-$5$ Jennings / Zassenhaus filtration of $F(x, y)$ inside $\mathbb{F}_5\langle\langle X, Y \rangle\rangle$ (noting $\gamma_{12}(F) \le \kappa_{12}(F)$, $\kappa_2(F) = F' \cdot F^5$, and $x^5, y^5 \in \kappa_5(F)$). At degree $11$ ($\bmod\,\mathcal{I}^{12}$, `M = 434` necklace coordinates), [`code/PairWidthThirteen.cpp`](../code/PairWidthThirteen.cpp) certifies every reduction step explicitly:

1. **Additive BCH reduction via root conjugation and power scaling (`step 0a`):** For any given fifth powers $u_i = w_i^5 = 1 + \delta_i$ ($\delta_i = (w_i - 1)^5 \in \mathcal{I}^5$), triple products $\delta_i \delta_j \delta_k \in \mathcal{I}^{15}$ vanish modulo $\mathcal{I}^{12}$, and $\log_1(z) = z - 3 z^2 \pmod 5$ satisfies
   $$
   \log_1(w_1^5 w_2^5 - 1) \equiv \log_5(w_1) + \log_5(w_2) + 3 [\delta_1, \delta_2] \pmod{\mathcal{I}^{12}}.
   $$
   Conjugating $w_1$ by $w_2^{-10} = (w_2^5)^{-2}$ defines $\widehat{w}_1 = w_2^{10} w_1 w_2^{-10}$, which differs from $w_1$ only by $[w_1^{-1}, w_2^{10}] \in \kappa_6(F)$ (preserving $w_1$'s projective line, slope $s_1$, quadratic $D$-exponent, cubic shifts, and quartic shifts, while merely shifting its $\kappa_6(F)$ perturbation tail) and satisfies $\log_5(\widehat{w}_1) \equiv \log_5(w_1) - 2 [\delta_1, \delta_2] \equiv \log_5(w_1) + 3 [\delta_1, \delta_2] \pmod{\mathcal{I}^{12}}$. Consequently, **the logarithm of the original product** satisfies $\log_1(w_1^5 w_2^5 - 1) \equiv \log_5(\widehat{w}_1) + \log_5(w_2) \pmod{\mathcal{I}^{12}}$ identically across all $2^{12} - 1$ monomials of `MagnusMod5(11)` (verified directly on `orig5` and `invhat` in `step 0a`). Iterating conjugation of $w_i$ by $w_j^{-10}$ for $i < j$ expresses $\log_1\bigl(\prod_{i=1}^m w_i^5 - 1\bigr) \equiv \sum_{i=1}^m \log_5(\widehat{w}_i) \pmod{\mathcal{I}^{12}}$ without altering the root partition or degrees $\le 4$ of any root. On the RHS, $W_1 - 1, W_2 - 1 \in \mathcal{I}^6$ and $Z - 1 \in \mathcal{I}^7$ ($Z \in \gamma_5(P)$) have pairwise products in $\mathcal{I}^{12}$, so $\log_1(W_1^a W_2^b Z - 1) \equiv a \log_1(W_1 - 1) + b \log_1(W_2 - 1) + (Z - 1) \pmod{\mathcal{I}^{12}}$ holds identically. Finally, $\log_5(w^r) = \log_1((1 + \delta)^r - 1) \equiv r \log_5(w) \pmod{\mathcal{I}^{15}}$ holds identically for all $r \in \{1..4\}$, so for any nonexceptional pair $a U + b V = c (U + t E)$ ($c = a + 2b \in \mathbb{F}_5^\times, t = c^{-1} b \in \mathbb{F}_5$), raising every conjugated root $\widehat{w}_i$ to the power $c^{-1} \equiv c^3 \pmod 5$ reduces all $20$ nonexceptional pairs to the $5$ normalized additive equations $\sum_{i=1}^m \log_5(\widetilde{w}_i) \equiv U + t E \pmod{\operatorname{Span}(\text{extra})}$.
2. **Jennings $\kappa_d(F)$ root classification, fifth-power perturbations, and degree-$5/6$ moments (`sp5.rk == 6`, `matches == 5`):**
   - Modulo $\kappa_2(F) = F' \cdot F^5$, $F / \kappa_2(F) \cong \mathbb{F}_5^2$. Every root $w_i \notin \kappa_2(F)$ lies on a unique projective line $w_i \equiv g_k^{s_i} h_i \pmod{\kappa_8(F)}$ ($k \in \{0..4, v\}, s_i \in \{1..4\}, h_i \in \kappa_2(F)$, keeping weight $7$ since $4 + 7 = 11$, while $\kappa_8(F)$ enters $(g_k^{s_i} h_i)^5$ only at degree $\ge 4 + 8 = 12$). In `ProjSetup(11)` (`d <= deg - 4 = 7`), `letters` explicitly includes $x^5, y^5 \in \kappa_5(F)$ alongside commutator generators of weights $2..7$ (so fifth-power perturbations inside $h_i$ are included in `m0_b`, `m2_11`, `m6_11`, `high_idx`, and `full_line`).
   - By the general $\mathcal{I}$-adic filtration argument, every `z` root $w_i \in \kappa_2(F) = F' \cdot F^5$ factors as $w_i = z f_5$ with $z \in F'$ ($z - 1 \in \mathcal{I}^2$) and arbitrary $f_5 \in F^5$ ($f_5 - 1 \in \mathcal{I}^5$), so $(w_i - 1)^5 \equiv (z - 1)^5 \pmod{\mathcal{I}^{13}}$ (or $\in \mathcal{I}^{25}$ when $z = 1$), reducing every $\kappa_2(F)$ fifth power modulo $\mathcal{I}^{12}$ to $\log_5(z)$ for $z \in F'$, which is spanned at degrees $10..11$ by `z_cols = {log5(D), log5(D [D, x]), log5(D [D, y])}` (cross-checked in `step 0a` across $D^a [D, x]^{b_1} [D, y]^{b_2} x^{5 c_x} y^{5 c_y}$ for $a, b_1, b_2 \in \{0..4\}$ and $c_x, c_y \in \{0, 1\}$).
   - Degree-$5$ independence of $g_0^5, \dots, g_4^5, g_v^5$ (`sp5.rk == 6`) forces $\sigma_k = \sum_{i \in L_k} s_i \equiv 0 \pmod 5$ ($m_k \in \{0\} \cup \{2, 3, \dots\}$), and exhaustive evaluation over all $5^6 = 15{,}625$ degree-$6$ moment tuples confirms $\mu = (\mu_0, \dots, \mu_4, \mu_v) \equiv (1 + \lambda, \dots, 1 + \lambda, \lambda) \pmod 5$ ($\lambda \in \mathbb{F}_5$, with $m_k = 0 \implies \mu_k = 0$).
3. **Verified symmetries and target-reduction guards:** Direct evaluation in `MagnusMod5(11)` verifies $\sigma_1 : (x, y) \mapsto (y x, y)$ invariance of $W_1, W_2$ and $y$-conjugation invariance of $U, V \bmod H$ and $H$ itself. Moreover, every early pair-difference DFS filter that reduces `S11.u` modulo `s_rel` explicitly asserts `s_rel.contains(S11.exc)`, ensuring $U + t E \equiv U \pmod{s_{\mathrm{rel}}}$ for all $t \in \mathbb{F}_5$.
4. **Mutually exhaustive 13-factor partition elimination ($\sum_{k} m_k + m_z \le 13$, $m_k \ne 1$):**

| Case ($\lambda \in \mathbb{F}_5$) | Active lines | Partition family $(m_0..m_4, m_v, m_z)$ ($m \le 13$) | Method in `PairWidthThirteen.cpp` | Survivors |
|---|---|---|---|---:|
| All $\lambda \in \mathbb{F}_5$ (`6` lines) | `01234v (+ z)` | `(2, 2, 2, 2, 2, 2, <=1)` (`6` pairs + full `z_cols`) | Exact `all_diff` DFS + `m0_b` + `z_cols` | **`0`** |
| All $\lambda \in \mathbb{F}_5$ (`6` lines) | `01234v` | `1 triple + 5 pairs, m_z = 0` (`tk = 0..5`) | Exact `all_diff` DFS + `trips[tk][mu]` + `m0_b` | **`0`** |
| $\lambda = 0$ (`5` horiz lines) | `01234 + z` | `(2..5, 2, 2, 2, 2, 0, *)` (`4` pairs + `1` free line + full `z`) | Superset span `full_line[fk] + z_cols + 4 m0_b` | **`0`** |
| $\lambda = 0$ (`5` horiz lines) | `01234 + z` | `(3, 3, 2, 2, 2, 0, <=1)` (`2` triples + `3` pairs + full `z`) | `all_diff` filter + `trips` $\times$ `trips` + `z_cols` | **`0`** |
| $\lambda = 0$ (`5` horiz lines) | `01234` | `(4, 3, 2, 2, 2, 0, 0)` (`1` quad + `1` triple + `3` pairs) | `all_diff` filter + `quads` $\times$ `trips` | **`0`** |
| $\lambda = 0$ (`5` horiz lines) | `01234` | `(3, 3, 3, 2, 2, 0, 0)` (`3` triples + `2` pairs) | Meet-in-the-middle on `3` `trips[T][1]` | **`0`** |
| $\lambda = 4$ ($\le 3$ horiz + `v`) | `<=3 horiz + v + z` | Any partition on $\le 3$ horizontal lines + `v` + `z` | Full line span across all $\binom{5}{3} = 10$ masks | **`0`** |
| $\lambda = 4$ (`4` horiz + `v`, $\sigma_c \to$ `0123v`) | `0123v` ($m_z = 0$) | Any partition on `0123v` with $m_z = 0$ | Full line span `0123v` without `z_cols` | **`0`** |
| $\lambda = 4$ (`0123v + z`, $m_z \ge 1$, $e_v = 0$) | `0123v + z` | `(2..4, 2, 2, 2, 0, 2, 1..3)` (`1` free horiz + `3p_h` + `1p_v` + `z`) | Superset span `full_line[fk] + z_cols` | **`0`** |
| $\lambda = 4$ (`0123v + z`, $m_z \ge 1$, $e_v = 0$) | `0123v + z` | `(3, 3, 2, 2, 0, 2, 1)` (`2` horiz triples + `2p_h` + `1p_v` + `z`) | `trips[t0][0]` $\times$ `trips[t1][0]` + full `z_cols` | **`0`** |
| $\lambda = 4$ (`0123v + z`, $m_z \ge 1$, $e_v = 1$) | `0123v + z` | `(2, 2, 2, 2, 0, 3, 1..2)` (`4p_h` + `1` vert triple + full `z`) | $y$-conj $a_0 = 0$ + `trips[5][4]` + full `z_cols` | **`0`** |
| $\lambda = 4$ (`0123v + z`, $m_z \ge 1$, $e_v = 1$) | `0123v + z` | `(3, 2, 2, 2, 0, 3, 1)` (`1t_h` + `3p_h` + `1t_v` + full `z`) | `trips[th][0]` $\times$ `trips[5][4]` + full `z_cols` | **`0`** |
| $\lambda = 4$ (`0123v + z`, $m_z = 1$, $e_v = 2$) | `0123v + z` | **`(2, 2, 2, 2, 0, 4, 1)`** (`4p_h` + `1` vert quad + `1z`) | Exact deg-7/8/9/10/11 solver (`m6_11` rk `227`) | **`0`** |

**Forced horizontal cubic matching and full `m6_11` degree-$11$ elimination of `(2, 2, 2, 2, 0, 4, 1)`:**
- On each horizontal line $k \in \{0, 1, 2, 3\}$, $m_k = 2$ with $\sigma_k = e_1 + e_2 \equiv 0 \pmod 5$ ($e_1 \in \{1..4\}$) and $\mu_k = e_1(\alpha_{k,1} - \alpha_{k,2}) \equiv 0 \pmod 5$ forces matched quadratic $D$-exponents $\alpha_{k,1} = \alpha_{k,2} = a_k$. At degree $7$ (`c7`), $U$, $V$, `z_cols`, and `full_line[5]` all lie in `sp7_v`, whereas the `8` horizontal cubic directions $\Delta_{7,1}(k), \Delta_{7,2}(k)$ ($k = 0..3$, verified independent of $a_k \in \mathbb{F}_5$) are $8$-dimensionally linearly independent modulo `sp7_v` (`sp7_all.rk == sp7_v.rk + 8`), forcing the two roots on every horizontal line $k \in \{0..3\}$ to share identical cubic coefficients (`m2_11`). Furthermore, `letters[5]` (`[[D, y], x]`) differs from `letters[4]` (`[[D, x], y]`) only in $\mathcal{I}^5$ (`d >= 5`), so `QIDX = {3, 4, 6}` spans all quartic perturbations modulo $\kappa_5(F)$.
- Tracking vertical cubic shifts $(b_{r,1}, b_{r,2}) \in \mathbb{F}_5^2$ at degree $8$ (`c8_feas = 125`), horizontal quartic differences `dg` at degree $9$ (`c9_feas = 18,125`), and horizontal cubic $\times$ quartic bilinear terms at degree $10$ eliminates `124 / 125` $(a, q_v, t)$ combinations, leaving **exactly `5` degree-$10$ survivors** (`c10_bil_feas = 5`, all directly asserted in `PairWidthThirteen.cpp` to occur at $a = (0, 4, 3, 2)$, $\beta = (1, 2, 3, 4)$, $e = (1, 3, 2, 4)$, $t = 3$ corresponding to $W_2^3 Z$, with `dg = 0`).
- Even with `dg = 0`, a matched horizontal pair can share a common cubic shift interacting with a $\kappa_5(F)$ difference in degree $5 + (3 - 1) + (5 - 1) = 11$. Including the full `m6_11[k][as[k]]` subspaces ($k = 0..3$, which allow arbitrary common cubic/quartic prefixes before any $\kappa_5(F)$ difference) alongside `extra`, `z_cols`, and vertical $\kappa_5(F)$ perturbations raises `sp11_anyz.rk` to **`227`** on each of the `5` survivors; solving for all $3{,}125$ degree-$10$ vertical quartic tuples (`qv4_sols.size() == 3125` asserted on each) and evaluating exact degree-$11$ fifth-power logarithms $\log_5(w_{v,\mathrm{cub}} \cdot q_4)$ across all $5 \times 3{,}125 = 15{,}625$ candidates yields **`0` survivors (`deg11_any_z = 0`)**.

Consequently, **every fifth-power product matching any of the $20$ nonexceptional pairs $W_1^a W_2^b Z$ ($a + 2b \not\equiv 0 \pmod 5$, $Z \in \gamma_5(P)$) modulo $\gamma_{12}(F)$ requires at least $14$ fifth powers ($m \ge 14$)**.

---

## 4. Exact Build and Replay Instructions

From `research/burnside-schreier` (after `scripts/packages.sh research/burnside-5`), keeping assertions enabled (do not pass `-DNDEBUG`):

```sh
(cd ../burnside-5 && lake build --wfail Burnside5.Core.EdgeCollapse Burnside5.Core.TripleCentral Mathlib.Data.Fintype.Perm Mathlib.Data.ZMod.Basic Mathlib.GroupTheory.PGroup Mathlib.GroupTheory.Perm.Basic)
(cd ../burnside-5 && lake env lean -j1 -s 131072 -DwarningAsError=true ../burnside-schreier/lean/InfinitePermAndTwistRow.lean)
SCRATCH_BIN="$(mktemp -d)"
c++ -O3 -std=c++17 -Wall -Wextra -Werror code/TwistSimpleAndPermObstructions.cpp -o "$SCRATCH_BIN/TwistSimpleAndPermObstructions"
"$SCRATCH_BIN/TwistSimpleAndPermObstructions"
c++ -O3 -std=c++17 -Wall -Wextra -Werror code/PairWidthThirteen.cpp -o "$SCRATCH_BIN/PairWidthThirteen"
"$SCRATCH_BIN/PairWidthThirteen"
rm -rf "$SCRATCH_BIN"
```
