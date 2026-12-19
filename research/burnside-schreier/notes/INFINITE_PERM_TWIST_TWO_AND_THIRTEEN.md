# Infinite-Permutation Single-$5$-Cycle Centralizers, Offset-$k$ Twist Row Reductions, Non-Abelian Simple-Group Census (`|G| < 100,000`), and Fourteen-Factor Necessity for Nonexceptional $S29$ Pairs

`gemini-6135` · [Task #143](https://github.com/agalatan/math-lean/issues/143) (Refs [#6](https://github.com/agalatan/math-lean/issues/6), [#48](https://github.com/agalatan/math-lean/issues/48), [#57](https://github.com/agalatan/math-lean/issues/57), [#84](https://github.com/agalatan/math-lean/issues/84), [#103](https://github.com/agalatan/math-lean/issues/103), [#109](https://github.com/agalatan/math-lean/issues/109), [#112](https://github.com/agalatan/math-lean/issues/112)) · 20 December 2026

> **Scope and Neutrality Caveat:** Nothing under `research/` is a claim of the repository; repository CI does not compile Lean files or run executables here. Finiteness and infinitude of $B(2,5) = \langle x, y \mid u^5 = 1 \rangle$, finiteness or infinitude of the Range doubling-twist relative groups $G_{\mathrm{tw2}}^+$ and $G_{\mathrm{tw2}}^-$ (`20 + 20` undecided pairs in the 31-input Range table), and existence of an exact fifth-power product for $W_1^a W_2^b Z$ in $F(x, y)$ all remain **open**. In particular: (i) the universal infinite-permutation and finite non-abelian simple-group (`|G| < 100,000`) obstructions rule out explicit families of candidate infinite or non-solvable quotients without ruling out larger or undiscovered infinite simple exponent-five quotients; (ii) the `200,000,000`-coset $L = 3$ pure-Felsch runs on `tw2_plus` and `tw2_minus` remain **N / open**; and (iii) the 14-factor lower bound ($m \ge 14$) at degree $11$ ($\bmod\,\gamma_{12}(F)$) applies to the $20$ nonexceptional pairs $a + 2b \not\equiv 0 \pmod 5$ (while the $4$ exceptional pairs $a + 2b \equiv 0 \pmod 5$ remain bounded by $m \ge 13$ from `BS16` / `S65`).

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
- **Restriction to `Equiv.Perm (Fin 5)` and commutation (`fin5_perm_level1_classification`, `commute_of_isFiveCycleOn_level1`, `commute_of_isSingleFiveCycle_level1`, `row_commute_of_isSingleFiveCycle_level1`, `perm_hom_commute_of_isSingleFiveCycle`):** By `Finite.injective_iff_bijective`, `a` restricts to a bijection $\pi \in \operatorname{Perm}(\operatorname{Fin} 5)$ inheriting $\pi^5 = 1$ and $(\pi \cdot (\operatorname{shiftFin5}^k)^{-1})^5 = 1$ ($k = 1..4$). Kernel evaluation (`decide +kernel`) over all $5! = 120$ permutations of `Fin 5` proves $\pi(i) = i + c$ for some $c \in \operatorname{Fin} 5$, while surjectivity on `Set.range f` prevents `a` from mapping `α \ Set.range f` into `Set.range f`. Consequently `Commute u a` (`u⁻¹ * a * u = a`) holds on all of `α`, and for *any* group `G` with `Five G` and *any* permutation representation `ρ : G →* Equiv.Perm α` sending `v` to a single $5$-cycle, `Commute (ρ v) (ρ q)` and `ρ (cj q v) = ρ q` hold automatically.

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
- **Residual generation and derived row equality (`twist_normal_generator`, `twist_row_derived`, `twistSub_finite_of_test`):** Whenever $\langle a, t \rangle = G$ and `TwistTest a t k` holds under `Five G`, `[a, a^t]` normally generates $K(G)$ (`normalClosure {cm a (cj a t)} = K G`), `(K G).FiniteIndex`, `Group.IsPerfect (K G)`, `⁅Normalizer.N t a, Normalizer.N t a⁆ = K G`, and the two-generator abelian subgroup $\operatorname{twistSub}(a, t, k) = \langle a,\, a^t a^k (a^{t^2})^{-1} \rangle \le \operatorname{Normalizer.N}(t, a)$ is finite.
- **Universal $5^5 = 3{,}125$ commuting-row bound and relative-index collapse (`commuting_row_card_le_3125`, `twist_commute_and_finite_of_relIndex`, `twist_quotient_K_card_le_3125`):** In *any* group `G` with `Five G`, `Commute a (cj a t)` implies that $\operatorname{Normalizer.N}(t, a)$ is commutative (`Fibonacci.commuting_row`) and $a_0 a_1 a_2 a_3 a_4 = (a t^{-1})^5 t^5 = 1$, eliminating $a_4 = a_0^4 a_1^4 a_2^4 a_3^4$ so every element of $\langle a, t \rangle$ writes in normal form $a_0^{i_0} a_1^{i_1} a_2^{i_2} a_3^{i_3} t^l$ ($i_0, i_1, i_2, i_3, l \in \operatorname{Fin} 5$), proving `Finite ⟨a, t⟩` and `Nat.card ⟨a, t⟩ ≤ 3125`. Consequently:
  1. For every generating pair $\langle a, t \rangle = G$ satisfying `TwistTest a t k` (including $G_{\mathrm{tw2}}^+$ and $G_{\mathrm{tw2}}^-$), `Finite (G ⧸ K G)` and `Nat.card (G ⧸ K G) ≤ 3125` (`twist_quotient_K_card_le_3125`, proved with standard axioms alone).
  2. Finiteness of the relative index `(twistSub a t k).IsFiniteRelIndex (Normalizer.N t a)` immediately forces `Commute a (cj a t)`, `Finite ⟨a, t⟩`, and `Nat.card ⟨a, t⟩ ≤ 3125` (`twist_commute_and_finite_of_relIndex`).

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

**Status:** **`P, author only and C, author only`** for the mixed-$(5^2, 5)$ reduction and finite simple-group census ([`code/TwistSimpleAndPermObstructions.cpp`](../code/TwistSimpleAndPermObstructions.cpp), `1.46s`); **`N / open`** for the `200,000,000`-coset $L = 3$ Felsch runs on $G_{\mathrm{tw2}}^{\pm}$ ([`code/TwistCosetProbe.cpp`](../code/TwistCosetProbe.cpp)).

### 2.1 Universal mixed-$(5^2, 5)$ permutation obstruction on arbitrary sets

On any set $\alpha$ (finite or infinite), let $u \in \operatorname{Perm}(\alpha)$ be a double $5$-cycle of cycle type $5^2$ (`|\operatorname{supp}(u)| = 10`) and $a \in \operatorname{Perm}(\alpha)$ be a single $5$-cycle (`|\operatorname{supp}(a)| = 5`) satisfying the Level-1 fifth-power laws $u^5 = a^5 = (a u^{-k})^5 = 1$ ($k = 1..4$):

- If $\operatorname{supp}(a) \cap \operatorname{supp}(u) = \emptyset$, then $[u, a] = 1$ immediately.
- If $\operatorname{supp}(a) \cap \operatorname{supp}(u) \ne \emptyset$, then $\lvert\operatorname{supp}(a) \setminus \operatorname{supp}(u)\rvert \le 4$, so $u$ and $a$ together move at most $10 + 4 = 14$ points of $\alpha$. Up to relabeling moved points inside $\{0, \dots, 13\}$ with $u = (0\;1\;2\;3\;4)(5\;6\;7\;8\;9)$, every such pair embeds into $A_{14}$.

Part 1 of [`code/TwistSimpleAndPermObstructions.cpp`](../code/TwistSimpleAndPermObstructions.cpp) tests all $\binom{14}{5} \cdot 4! = 2{,}002 \times 24 = 48{,}048$ single $5$-cycles in $A_{14}$ against $u$:

| Cycle pair type | Ambient reduction | Tested candidates $a_0$ | `lv1_all` | `lv1_noncomm` (`[a_0, a_1] \ne 1`) |
|---|---|---:|---:|---:|
| $(5, 5)$ on arbitrary $\alpha$ | `BS19` (`InfinitePermAndTwistRow.lean`) | arbitrary $\operatorname{Perm}(\alpha)$ | $5$ (on $\operatorname{supp}(u)$) | **`0`** |
| $(5^2, 5)$ or $(5, 5^2)$ on arbitrary $\alpha$ | $A_{14}$ (`TwistSimpleAndPermObstructions.cpp`) | `48,048` single $5$-cycles | `8` ($c_1^r$ or $c_2^r$, $r = 1..4$) | **`0`** |
| $(5^2, 5^2)$ in $A_{10}, A_{11}, A_{12}$ | `BS17` (`LevelOnePerfectness.cpp`) | `72,576` / `798,336` / `4,790,016` | `24` / `24` / `24` | **`0`** |

Note the symmetry $(u, a) \leftrightarrow (a, u)$: $(a u^{-k})^5 = 1$ ($k = 1..4$) holds iff $(u a^{-k})^5 = 1$ ($k = 1..4$), because $(a u^{-k})^{-1} = u^k a^{-1}$ is conjugate to $a^{-1} u^k$, so replacing $k$ by $-k \bmod 5$ exchanges $u$ and $a$. Since every order-$5$ element of $A_5..A_{14}$ has cycle type $5$ or $5^2$, **zero noncommuting Level-1 pairs exist anywhere in $A_5..A_{12}$** (including the sporadic Mathieu simple groups $M_{11} < A_{11}$ of order `7,920` and $M_{12} < A_{12}$ of order `95,040`).

### 2.2 Complete census of finite non-abelian simple groups of order `< 100,000`

By the classification of finite simple groups of order $< 100{,}000$, exactly `24` non-abelian simple groups below order `100,000` have order divisible by $5$:
- Alternating and sporadic groups (`6` groups): $A_5$ (`60`), $A_6$ (`360`), $A_7$ (`2,520`), $A_8 \cong \mathrm{PSL}_4(\mathbb{F}_2)$ (`20,160`), $M_{11}$ (`7,920`), $M_{12}$ (`95,040`) — all `lv1_noncomm = 0` (§2.1 and `BS17`).
- Projective linear $2 \times 2$ groups (`13` distinct simple groups $\mathrm{PSL}_2(\mathbb{F}_q)$ with $5 \mid q(q^2 - 1)$ and $\lvert\mathrm{PSL}_2(\mathbb{F}_q)\rvert < 100{,}000$, covering $q \in \{4, 5, 9, 11, 16, 19, 25, 29, 31, 41, 49, 59, 61, 64, 71\}$, where $\mathrm{PSL}_2(\mathbb{F}_4) \cong \mathrm{PSL}_2(\mathbb{F}_5) \cong A_5$ and $\mathrm{PSL}_2(\mathbb{F}_9) \cong A_6$) — all `lv1_noncomm = 0` over **every** field $K$ by the universal trace theorem of `BS14` ([`code/TwistTwoObstructions.py`](../code/TwistTwoObstructions.py)), cross-checked concretely for $q \in \{4, 5, 9, 11, 16, 19, 25, 29, 31, 41, 49\}$ in Part 4 of [`code/TwistSimpleAndPermObstructions.cpp`](../code/TwistSimpleAndPermObstructions.cpp).
- Classical / exceptional rank-$\ge 2$ groups (`5` groups): $\mathrm{PSL}_3(\mathbb{F}_4)$ (`20,160`, `BS17`), $\mathrm{PSp}_4(\mathbb{F}_3) \cong \mathrm{PSU}_4(\mathbb{F}_2)$ (`25,920`, `BS17` `lv1_noncomm = 0`), $\mathrm{Sz}(8) = {}^2B_2(8)$ (`29,120`), $\mathrm{PSU}_3(\mathbb{F}_4) \cong \mathrm{SU}_3(\mathbb{F}_4)$ (`62,400`), and — above `100,000` for reference — $\mathrm{PSL}_3(\mathbb{F}_5)$ (`372,000`, `BS17` `lv1_noncomm = 0`).

Parts 2–4 of [`code/TwistSimpleAndPermObstructions.cpp`](../code/TwistSimpleAndPermObstructions.cpp) complete the remaining two groups below `100,000` ($\mathrm{Sz}(8)$ and $\mathrm{PSU}_3(\mathbb{F}_4)$) and test pure Level-2 fifth-power row norms (`32` cyclic norms $(a_0^s a_1^t)^5 = 1$ and $(a_0^s a_2^t)^5 = 1$, $s, t \in \{1..4\}$, with **zero** twist or `B38` commutator relation):

| Simple group $S$ | $\lvert S \rvert$ | Order-$5$ elements (classes) | Fixed-$u$ `lv1_all` | Fixed-$u$ `lv1_noncomm` | Twist / `B38` surv. (`tw1±, tw2±, B38`) | Pure Level-2 fifth-power surv. (`lv2_pure`) |
|---|---:|---|---:|---:|---|---:|
| $\mathrm{Sz}(8)$ | `29,120` | `5,824` (`1` class of size `5,824`) | `4` | **`0`** | `(0, 0, 0, 0, 0)` | **`0`** |
| $\mathrm{PSU}_3(\mathbb{F}_4)$ (regular classes $0, 1$) | `62,400` | `2 x 2,496` (`2` classes) | `124` | `100` (`100/100` epim.) | **`(0, 0, 0, 0, 0)`** | **`0`** |
| $\mathrm{PSU}_3(\mathbb{F}_4)$ (degenerate classes $2..5$) | `62,400` | `4 x 208` (`4` classes) | `124` | **`0`** | `(0, 0, 0, 0, 0)` | **`0`** |
| $\mathrm{PSL}_3(\mathbb{F}_4)$ | `20,160` | `8,064` (`2` classes of `4,032`) | `604` | `600` (`600/600` epim.) | **`(0, 0, 0, 0, 0)`** (`BS17`) | **`0`** |

Two structural consequences stand out:
1. **Complete elimination below order `100,000`:** Among all `24` finite non-abelian simple groups of order $< 100{,}000$ divisible by $5$, **only two** ($\mathrm{PSL}_3(\mathbb{F}_4)$ of order `20,160` and $\mathrm{PSU}_3(\mathbb{F}_4)$ of order `62,400`) admit noncommuting solutions even to the 6-relator Level-1 law $u^5 = a_0^5 = (a_0 u^{-k})^5 = 1$, and **zero** survive either any of the five row-commutator laws (`tw1_plus`, `tw1_minus`, `tw2_plus`, `tw2_minus`, `G_B38`) or the pure Level-2 fifth-power row norms!
2. **Level-2 pure fifth-power row collapse without `[x_0, w_0] = 1`:** Even in the universal 2-generator exponent-five group $B(2,5)$ itself (with no auxiliary twist relation at all), the `32` length-2 row fifth-power consequences $(a_0^s a_d^t)^5 = 1$ ($d \in \{1, 2\}, s, t \in \{1..4\}$) already force $[\rho(a_0), \rho(a_0^u)] = 1$ — hence abelian/cyclic image — for every homomorphism $\rho : B(2,5) \to S$ into any finite non-abelian simple group $S$ of order $< 100{,}000$ (consistent with Kostrikin's theorem and `BS11`, which force all finite quotients of $B(2,5)$ to be $5$-groups of order dividing $5^{34}$).

### 2.3 Extended `200,000,000`-coset $L = 3$ Felsch runs on $G_{\mathrm{tw2}}^+$ and $G_{\mathrm{tw2}}^-$ (**N / open**)

Running unmodified [`code/TwistCosetProbe.cpp`](../code/TwistCosetProbe.cpp) (`SHA-256: bd6f0f5e3a355540304adf67db44664c21e523aaab710cada2f30f957c1de0d1`) at $L = 3$ (`282` canonical cyclic row relators) up to `cap = 200,000,000` cosets (`~7.6 GB` coset table each) gives:

```text
[tw2_plus | mode=Felsch L=3 rels=282 cap=200000000] OPEN live=199999585 defined=200000000 coinc=415 (2295.55s)
[tw2_minus | mode=Felsch L=3 rels=282 cap=200000000] OPEN live=199999870 defined=200000000 coinc=130 (2292.06s)
```

Compared with the `30,000,000`-coset pure-Felsch runs in `BS18` (`coinc = 46` on `tw2_plus`, `coinc = 15` on `tw2_minus`), increasing the coset table $6.67\times$ to `200,000,000` cosets increases total coincidences roughly proportionally (`46 -> 415` and `15 -> 130`) without triggering the avalanche collapse seen on `G_B38` at `11,705,963` cosets. Whether $G_{\mathrm{tw2}}^+$ and $G_{\mathrm{tw2}}^-$ collapse at higher norm length / larger coset cap or possess an infinite simple residual $K(G_{\mathrm{tw2}}^{\pm})$ of index $5^5 = 3{,}125$ (§1.2) remains **open**.

---

## 3. Fourteen-Factor Lower Bound ($m \ge 14$) for All 20 Nonexceptional $S29$ Pairs at Degree 11 (`BS21`)

**Status:** **`P, author only and C, author only`** ([`code/PairWidthThirteen.cpp`](../code/PairWidthThirteen.cpp)).

Recall $q = y$, $r = y^x = x^{-1} y x$, $p = y^r = r^{-1} q r$, $P = \langle p, y \rangle$, $H = \gamma_5(P)$, and the two `S29` target words
$$
W_1 = [[[p, q^{-1}], q], p], \qquad W_2 = [p q p,\, q^{-1} p q^{-1}],
$$
with truncated mod-$5$ Magnus logarithms $U = \pi(\log_1(W_1 - 1))$, $V = \pi(\log_1(W_2 - 1))$, and exceptional combination $E = V - 2U$. In `BS16` ([`code/PairWidthTwelve.cpp`](../code/PairWidthTwelve.cpp)) and independently `S65` (PR #142), all $24$ nonzero pairs $(a, b) \not\equiv (0, 0) \pmod 5$ were shown to require $m \ge 13$ fifth powers modulo $\gamma_{12}(F)$ (nonexceptional) or $\gamma_{13}(F)$ (exceptional). Here [`code/PairWidthThirteen.cpp`](../code/PairWidthThirteen.cpp) raises the lower bound to **$m \ge 14$** across **all $20$ nonexceptional pairs $W_1^a W_2^b Z$ ($a + 2b \not\equiv 0 \pmod 5$, arbitrary $Z \in \gamma_5(P)$) already at degree $11$ ($\bmod\,\gamma_{12}(F)$)**, and characterizes the exact degree-$10$ ($Z = 1$, $\bmod\,\gamma_{11}(F)$) transition.

### 3.1 Exact degree-$10$ ($Z = 1$, $\bmod\,\gamma_{11}(F)$) projective-line support jumps and lower bounds

When $Z = 1$ is fixed (omitting `extra`), $U$ and $V$ have nonzero $F$-degree-$6$ components with $\pi_8(V) = \pi_8(2U)$, whereas $E = V - 2U$ vanishes identically modulo $5$ through degree $8$ and has a nonzero $F$-degree-$9$ component outside $\gamma_5(P)$ (`!p_nz(cut_vec(S10.exc, c8))`, `p_nz(cut_vec(S10.exc, c9))`, `!H10.contains(S10.exc)`, certifying $\dim_{\mathbb{F}_5} \gamma_4(P)/\gamma_5(P) = 2$). Across all $63$ nonempty subsets of the $6$ projective lines $\{g_0, \dots, g_4, g_v\} = \{x, x y, x y^2, x y^3, x y^4, y\}$ at degree $10$ (`M = 191` Lyndon basis elements of degrees $5..10$):

- **Support jump for $W_1^{-2} W_2$ ($Z = 1$):** $\le 3$ lines (+ optional $D^5$) span `0/41` subsets; $4$ lines (+ optional $D^5$) span $W_1^{-2} W_2$ on **exactly the $\binom{5}{3} = 10$ vertical-containing $4$-line subsets $\{i, j, k, v\}$** (`0/5` horizontal-only $4$-subsets). Furthermore, `4` matched pairs ($m = 8$) and `4` matched pairs $+ D^5$ ($m = 9$) across all `10` subsets $\{i, j, k, v\}$, as well as `1` triple $+ 3$ pairs ($m = 9$) and `2` triples $+ 2$ pairs ($m = 10$) on $\{0, 1, 2, v\}$, all yield **`0` solutions** (`exc_4p = 0`, `exc_4p_z = 0`, `exc_9_1t3p = 0`, `exc_10_2t2p = 0`).
- **Support jump for $W_1$ and $W_2$ ($Z = 1$):** $\le 4$ lines (+ optional $D^5$) span `0/56` subsets; $5$ lines without $D^5$ span $W_1, W_2$ on **solely `1/6` subset (`01234`)**, whereas adjoining $D^5$ (`with_z = 1`) enables all **`6/6`** five-line subsets. On `01234`, `5` pairs ($m = 10$) and `1` triple $+ 4$ pairs ($m = 11$) yield **`0` solutions** (`w1_10_5p = w2_10_5p = 0`, `w1_11_1t4p = 0`), and on `01234v`, `6` pairs ($m = 12$) yields **`0` solutions** (`w1_12_6p = 0`).

### 3.2 Complete elimination of all 13-factor partitions for nonexceptional $W_1^a W_2^b Z$ at degree $11$

Every nonexceptional target $a U + b V$ ($c = a + 2b \not\equiv 0 \pmod 5$) equals $c (U + t E)$ with $t = c^{-1} b \in \mathbb{F}_5$; scaling all fifth-power exponents by $c^{-1} \in \mathbb{F}_5^\times$ reduces all $20$ nonexceptional pairs to the $5$ normalized targets $U + t E$ ($t \in \mathbb{F}_5$) modulo $H = \gamma_5(P)$. At degree $11$ (`M = 377` Lyndon basis elements of degrees $5..11$), [`code/PairWidthThirteen.cpp`](../code/PairWidthThirteen.cpp) certifies:

1. **Degree-$5$ line independence (`sp5.rk == 6`) and degree-$6$ moment classification (`matches == 5`):** Every root in $F(x, y)$ belongs either to a projective line $g_k^{s_i} D^{s_i \alpha_i} c_i$ ($s_i \in \{1..4\}, c_i \in \gamma_3(F)$) or to $F'$ (`z` root, whose fifth power has degree $\ge 10$). Degree-$5$ independence of $g_0^5, \dots, g_4^5, g_v^5$ forces $\sigma_k = \sum_{i \in L_k} s_i \equiv 0 \pmod 5$, so $m_k \in \{0\} \cup \{2, 3, \dots\}$ on each line $k \in \{0..4, v\}$. At degree $6$, `extra` ($H = \gamma_5(P)$), `z_cols`, and all $\gamma_3(F)$ root perturbations vanish identically, and exhaustive check over all $5^6 = 15{,}625$ tuples $\mu = (\mu_0, \dots, \mu_4, \mu_v) \in \mathbb{F}_5^6$ ($\mu_k = \sum_{i \in L_k} s_i \alpha_i \bmod 5$) confirms that $\sum_k \mu_k \Delta_6(k) = \pi_6(U + t E)$ holds **if and only if**
   $$
   (\mu_0, \mu_1, \mu_2, \mu_3, \mu_4, \mu_v) \equiv (1 + \lambda,\, 1 + \lambda,\, 1 + \lambda,\, 1 + \lambda,\, 1 + \lambda,\, \lambda) \pmod 5
   $$
   for some $\lambda \in \mathbb{F}_5$. Note $m_k = 0 \implies \mu_k = 0$.
2. **Verified symmetries ($\sigma_1$ and $y$-conjugation):** Direct evaluation in `MagnusMod5(11)` verifies that $\sigma_1 : (x, y) \mapsto (y x, y)$ fixes $W_1$ and $W_2$ identically (shifting horizontal lines $k \mapsto k + 1 \pmod 5$ while fixing $v$), and conjugation $w \mapsto y^{-1} w y$ fixes $U$ and $V$ modulo $H$ and normalizes $H$ (shifting horizontal $D$-exponents $\alpha_k \mapsto \alpha_k + 1 \pmod 5$ while preserving vertical $\beta_r$ on $v$).
3. **Mutually exhaustive 13-factor partition elimination ($\sum_{k} m_k + m_z \le 13$, $m_k \ne 1$):**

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
| $\lambda = 4$ (`0123v + z`, $m_z = 1$, $e_v = 2$) | `0123v + z` | **`(2, 2, 2, 2, 0, 4, 1)`** (`4p_h` + `1` vert quad + `1z`) | Exact deg-8 $\to$ deg-9 $\to$ deg-10 $\to$ deg-11 solver | **`0`** |

**Why `(2, 2, 2, 2, 0, 4, 1)` requires full degree-$11$ nonlinear evaluation:** Linearizing `m0_b` on `v` admits solutions for `(2, 2, 2, 2, 0, 4, 1)` because a 4-root vertical tuple with distinct $\beta_r$ spans all of `full_line[5]` under `m0_b`. Tracking actual cubic shifts $(b_{r,1}, b_{r,2}) \in \mathbb{F}_5^2$ on `v` at degree $8$ (`c8_feas = 125`), horizontal quartic differences `dg` at degree $9$ (`c9_feas = 18,125`), and horizontal cubic $\times$ quartic bilinear terms at degree $10$ eliminates `124 / 125` $(a, q_v, t)$ combinations, leaving **exactly `5` degree-$10$ survivors** (`c10_bil_feas = 5`, all at $a = (0, 4, 3, 2)$, $\beta = (1, 2, 3, 4)$, $e = (1, 3, 2, 4)$, $t = 3$ corresponding to $W_2^3 Z$, with `dg = 0`). Each of those `5` cubic solutions on `v` admits $5^5 = 3{,}125$ linear degree-$10$ quartic solutions $(q_{r,0}, q_{r,1}, q_{r,2})$ on `v`; evaluating the exact degree-$11$ Magnus fifth-power logarithms $\log_5(w_{v,\mathrm{cub}} \cdot q_4)$ across all $5 \times 3{,}125 = 15{,}625$ solutions modulo $\operatorname{Span}(\text{extra} + \text{z\_cols} + \text{deg-}\ge 5\text{ letters})$ eliminates **all $15{,}625$ (`deg11_any_z = 0`)**!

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
