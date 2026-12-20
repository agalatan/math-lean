# Evaluation of Adian's Aperiodic-Sequence Machinery at $n = 5$, Sharp Cube-Free Collisions, the $1{,}598{,}400$-Letter Positive Square-Free Aršon Kernel Word, and Infinite Residual Towers

`gemini-6135` · [Task #159](https://github.com/agalatan/math-lean/issues/159) (Refs [#6](https://github.com/agalatan/math-lean/issues/6), [#84](https://github.com/agalatan/math-lean/issues/84), [#103](https://github.com/agalatan/math-lean/issues/103), [#143](https://github.com/agalatan/math-lean/issues/143)) · 20 December 2026

> **Scope and Neutrality Caveat:** Nothing under `research/` is a claim of the repository; repository CI does not compile Lean files or run executables here. Finiteness and infinitude of $B(2,5) = \langle x, y \mid u^5 = 1 \rangle$ remain **open**. In particular: (i) the collapse of positive cube-free binary pairs (`U22 = V22`, `U24 = V24`, `U28 = V28` in $B(2,5)$) and the breakdown of torsion-free central cyclic covers over any exponent-five group containing $C_5 \times C_5$ (unconditionally including $R(2,5)$ and every non-cyclic finite exponent-five group, and $B(2,5)$ conditional on an $\mathbb{F}_5$-independent commuting pair in $B(2,5)$) rule out direct transplantation of Adian's $n \ge 665$ cube-free and central-extension arguments to $n = 5$, without proving finiteness of $B(2,5)$; (ii) the `1,598,400`-letter positive square-free contiguous Aršon subword $S_{\min} = A_{15}[773{,}091 \dots 2{,}371{,}490]$ satisfies $\tau(S_{\min}) = 1$ in $R(2,5)$ (hence $\tau(S_{\min}) \in K = \ker(B(2,5) \to R(2,5))$), while whether $\tau(S_{\min}) = 1$ or $\tau(S_{\min}) \ne 1$ in ordinary $B(2,5)$ is **open**; and (iii) under $\neg\operatorname{Finite} B(2,5)$, the midpoint-descent sequence satisfies $u_k \ne 1$, $\neg\operatorname{Commute}(x_k, y_k)$, and $u_k \in \gamma_{2k+1}(B(2,5))$ (whereas $u_k = 1$ for all $k \ge 6$ if $B(2,5) \cong R(2,5)$), while the Aršon-modulated conjugation tower $T_0 = g$, $T_{k+1} = (p^{e_k})^{T_k}$ satisfies $\neg\operatorname{Commute}(p, T_k)$, adjacent non-power separation $T_{k+1} \ne T_k^r$, and distinct-symbol separation $T_{k+1} \ne T_{m+1}$ whenever $\operatorname{arsonSym} k \ne \operatorname{arsonSym} m$ (including every adjacent step $T_{k+1} \ne T_{k+2}$) under $g \in N \trianglelefteq G$ with $p \bmod N$ of order $5$ (same-symbol separation for $\operatorname{arsonSym} k = \operatorname{arsonSym} m$ with $k \ne m$ remains **open**, and in a finite quotient $T_k$ has finite range without becoming periodic).

---

## 1. Machine-Checked Lean 4 Formalization: `< 2/5` Overlap, Cube-Free Collisions, Central-Cover Obstruction, and Residual Towers (`BS22`)

**Status:** **`Lean, local (author only)`** ([`lean/AdianArsonAndResidualTowers.lean`](../lean/AdianArsonAndResidualTowers.lean); `37` public `theorem` declarations, `0` warnings under `-DwarningAsError=true`, `0` `sorry`, `0` lines `> 100` chars; **100% standard Lean axioms only** — `1` depends on no axioms, `8` use `[propext]` only, `5` use `[propext, Quot.sound]` only, and `23` use `[propext, Classical.choice, Quot.sound]` only, with zero `native_decide` or `PC.rank_test` dependencies).

### 1.1 Mathematical comparison with Adian (1979) and Aršon (1937)

In S. I. Adian's proof that $B(m, n)$ is infinite for $m \ge 2$ and odd $n \ge 665$ (*The Burnside Problem and Identities in Groups*, Springer, 1979, Chapters I, VI, VII), aperiodicity enters through three distinct constructions built on S. E. Aršon's infinite square-free ternary word $A_\infty$ (*Mat. Sb.* 2(44) (1937), 769–779):

1. **Cube-free binary words $\nu(A_r) \in \{x, y\}^+$ (Adian I.3.3, IV.2.16, VI.1.5):** Mapping $(0, 1, 2) \mapsto (xy,\ xyx,\ xy^2x)$ produces an infinite cube-free positive word; for odd $n \ge 665$, no two distinct cube-free positive words are equal in $B(2, n)$, because any rank-$\alpha$ transformation requires a periodic overlap exceeding $(q + 26)/n \approx 116/665 < 1/3$ of a period $E^n$.
2. **Square-free ternary words $\tau(A_r)$ on $\{y x y^{-1},\ y^2 x y^{-2},\ y^4 x y^{-4}\}^+$ (Adian VI.2.8, VI.3.7):** Used to construct non-abelian subgroups isomorphic to $B(3, n)$ and non-periodic words without involutions.
3. **Torsion-free central cyclic cover $A(m, n)$ of $B(m, n)$ (Adian VII.1.6–VII.1.9):** Adjoining a central generator $d$ and replacing $E^n = 1$ by $E^n = d$ across the inductive periodic-root set $\bigcup_{\alpha} \mathcal{E}_\alpha$ yields a torsion-free group $A(m, n)$ with $A(m, n)/\langle d \rangle \cong B(m, n)$ and $\bigcap_{k \ge 1} [A(m, n)]^{n^k} = \{1\}$, because for $n \ge 665$ every finite subgroup of $B(m, n)$ is cyclic (Adian VI.1.7).

Evaluating all three pillars at $n = 5$ in [`lean/AdianArsonAndResidualTowers.lean`](../lean/AdianArsonAndResidualTowers.lean) yields four exact structural theorems:

1. **The `< 2/5` Fifth-Power Overlap Bound and Aršon–Adian Combinatorics on Words (`fifth_power_subword_hasSquare`, `squareFree_subword_fifth_power_lt`, `arson_length`, `arson_prefix`, `arson_adj_ne`, `arsonSym_ne_succ`, `adianNu_injective`):**
   - Every contiguous subword $w$ of a fifth power $e^5$ ($e \ne \varepsilon$) satisfying $|w| \ge 2|e|$ begins with the nonempty square $((e^5.\mathrm{drop}\,|p|).\mathrm{take}\,|e|)^2$ (`fifth_power_subword_hasSquare`). Contrapositively, **every square-free contiguous subword $w$ of any fifth power $e^5$ satisfies $|w| < 2|e|$, i.e. $5|w| < 2|e^5|$** (`squareFree_subword_fifth_power_lt`). Because `< 2/5` is strictly below the half-period Dehn threshold `1/2`, no single fifth-power relator $e^5 = 1$ can shorten a square-free word in isolation.
   - Formalizes Aršon's position-parity recursion `arson : ℕ → List (Fin 3)` (`|arson n| = 3^n`, `arson n <+: arson (n + 1)`), proves that consecutive symbols of every stage `arson n` and of the infinite limit `arsonSym : ℕ → Fin 3` are distinct (`arson_adj_ne`, `arsonSym_ne_succ`), and proves injectivity of Adian's binary substitution `adianNu` (`adianNu_injective`).

2. **Sharp Collapse of Positive Cube-Free Binary Words at Lengths $22$, $24$, and $28$ (`u22_eq_v22_of_two_fifths`, `u24_eq_v24_of_two_fifths`, `u22_eq_v22_of_five`, `u24_eq_v24_of_five`, `u28_eq_v28_of_five`):**
   - For $n = 5$, `< 3/5` exceeds $1/2$: a cube-free word can contain nearly three full periods of a fifth power (`14` of `25` letters of $(x y x y x)^5$, and `5` of `10` letters of $(x y)^5$).
   - Setting $z = x y$, $w = y x$, $p = x y x y x$, and $q = y x y x y$, consider the distinct positive words
     $$
     \begin{aligned}
     U_{22} &= p^2 z q^2 = \mathtt{xyxyxxyxyxxyyxyxyyxyxy}, &
     V_{22} &= q^2 w p^2 = \mathtt{yxyxyyxyxyyxxyxyxxyxyx},\\
     U_{24} &= p^2 z^2 q^2 = \mathtt{xyxyxxyxyxxyxyyxyxyyxyxy}, &
     V_{24} &= q^2 w^2 p^2 = \mathtt{yxyxyyxyxyyxyxxyxyxxyxyx},\\
     U_{28} &= (x y q y x)\, p^2\, (x y q y x), &
     V_{28} &= (y x p x y)\, q^2\, (y x p x y).
     \end{aligned}
     $$
   - Kernel evaluation via the verified cube detector `isCubeFree_of_hasCubeB_false` (`[propext, Quot.sound]` only, zero `native_decide`) certifies `IsCubeFree` for all six words (`u22_isCubeFree`, `v22_isCubeFree`, `u24_v24_cubeFree_and_ne`, `u28_v28_cubeFree_and_ne`).
   - Using the free-group identities $z^5 = p q$ and $z = p w p^{-1}$ ($z^k p = p w^k$), Lean proves explicit 6-factor free-group fifth-power conjugate factorizations (`[propext]` only, requiring **zero** exponent hypothesis on $G$):
     $$
     U_{20+2k} V_{20+2k}^{-1}
     = \mathrm{cj}(z^5, p z^{-k} p^{-2})
       \cdot \mathrm{cj}(z^5, p^2 z^{-k} p^{-2})
       \cdot \mathrm{cj}(p^5, z^{-k} p^{-2})^{-1}
       \cdot \mathrm{cj}(z^5, p^{-3})^{-1}
       \cdot \mathrm{cj}(z^5, p^{-4})^{-1}
       \cdot p^5
     \quad (k \in \{1, 2\}).
     $$
     Consequently, **just the two fifth-power equations $(x y)^5 = 1$ and $(x y x y x)^5 = 1$ force $U_{22} = V_{22}$ and $U_{24} = V_{24}$ in every group $G$** (`u22_eq_v22_of_two_fifths`, `u24_eq_v24_of_two_fifths`). For $U_{28}$ and $V_{28}$, a sound tail-recursive free-reduction normalizer on `List Lit` (`evalWord_freeReduce`, `evalWord_conjPow5From`) proves `evalPos x y u28 = evalPos x y v28` under `Five G` (`u28_eq_v28_of_five`, `[propext]` only) from an explicit 19-factor fifth-power certificate of root length $\le 5$.

3. **Breakdown of Adian's `VII.1.6` Torsion-Free Central Cyclic Cover Under $C_5 \times C_5$ (`no_torsionFree_central_cover_of_c5_sq`):**
   - Let $\pi : A \to G$ be any homomorphism into an exponent-five group $G$ (`Five G`) with central cyclic kernel $\ker\pi = \langle d \rangle \le Z(A)$ (`d ∈ center A`). Suppose $G$ contains two commuting elements $\pi(u), \pi(v)$ that are $\mathbb{F}_5$-independent, i.e. generate $C_5 \times C_5$ (for instance $\bar{x}$ and a non-identity central class-12 commutator in $R(2,5)$, or any commuting pair in a finite exponent-five group of order $\ge 25$ where neither is a power of the other; note that an arbitrary commuting pair $a, a^t$ can coincide, and an independent commuting pair in $R(2,5)$ does not automatically lift to a commuting pair in $B(2,5)$ without an ordinary-group commutation proof).
   - Since $[\pi(u), \pi(v)] = 1$, $c = [u, v] = u^{-1} v^{-1} u v \in \ker\pi \le Z(A)$ and $u^5 \in \ker\pi \le Z(A)$. If $c \ne 1$, then $(u^v)^5 = (u c)^5 = u^5 c^5$ and $(u^v)^5 = (u^5)^v = u^5$ give $c^5 = 1$, producing a non-identity order-$5$ element in $A$. If $c = 1$, then $u v = v u$, $u^5 = d^a$, and $v^5 = d^b$; either $5 \mid a$ ($a = 5q$, giving $w = u d^{-q} \ne 1$ with $w^5 = 1$) or $5 \nmid a$ ($k a + b = 5q$ for some $k \in \operatorname{Fin} 5$, giving $w = u^k v d^{-q} \ne 1$ with $w^5 = 1$). Thus **no central cyclic extension of $R(2,5)$ — or of any exponent-five group containing $C_5 \times C_5$ — can be torsion-free** (and likewise for $B(2,5)$ conditional on $B(2,5)$ containing $C_5 \times C_5$).

4. **Two Infinite Residual Tower Constructions and 7-Syllable 2-Step Tower Centralizers (`mid_descent_finite_iff`, `infinite_imp_uSeq_ne_one`, `uSeq_mem_lcs`, `uSeq_mem_K`, `arsonTower_pair_finite_iff`, `arsonTower_not_commute`, `arsonTower_ne_pow_prev`, `arsonRes_mem_normal`, `arsonTower_sep_of_diff_arsonSym`, `finite_pair_of_commute_1141144`, `finite_pair_of_commute_1142144`):**
   - **Midpoint-descent tower (`uSeq`, `vSeq`):** Iterating $(a, b) \mapsto (v^{u^{-1}}, v^u)$ (`u = a b^{-1}`, $v = u^2 a = \operatorname{mid}(a, b)$) from $(x_0, y_0) = (x, (x^y)^{-1})$ satisfies $y_1 = x_1^{u^2}$ and $\langle x_1, u^2 \rangle = \langle u, v \rangle = \langle a, b \rangle$ under `Five G`. Applying `Burnside.Single.adjacent` inductively proves $\operatorname{Finite}\langle x_k, y_k \rangle \leftrightarrow \operatorname{Finite}\langle x, y \rangle$ for all $k \in \mathbb{N}$ (`mid_descent_finite_iff`). Simultaneously, writing $[a, b] := \mathrm{cm}(a, b) = a^{-1} b^{-1} a b$, the exact identities $v_0 = x^5 \cdot [x, y]^{x^3} \cdot [x, y]^x \in \gamma_2(G)$ and $u_{k+1} = [v_k^{-1}, u_k^2]^{u_k^{-1}}$ prove by simultaneous induction that **$u_k \in \gamma_{2k+1}(G)$ (`lowerCentralSeries (2 * k)`) for every $k \in \mathbb{N}$** (`uSeq_mem_lcs`). Consequently, $u_k \in K(G)$ for all $k \ge 6$ whenever $\gamma_{13}(G) \le K(G)$ (`uSeq_mem_K`), while $\neg\operatorname{Finite}\langle x, y \rangle \implies \forall k \in \mathbb{N},\ u_k \ne 1 \land \neg\operatorname{Commute}(x_k, y_k)$ (`infinite_imp_uSeq_ne_one`).
   - **Aršon-modulated conjugation tower (`arsonTower`, `arsonRes`):** Given any pair $(p, g)$ and exponent stream $e : \mathbb{N} \to \mathbb{N}$ with $5 \nmid e_k$ (in particular $e_k = \operatorname{arsonExp}(\operatorname{arsonSym} k) \in \{1, 2, 4\}$), define $T_0 = g$ and $T_{k+1} = (p^{e_k})^{T_k}$. Since $\langle p^{e_k}, t \rangle = \langle p, t \rangle$, `Burnside.Single.adjacent` proves $\operatorname{Finite}\langle p, T_k \rangle \leftrightarrow \operatorname{Finite}\langle p, g \rangle$ for **every** $k \in \mathbb{N}$ (`arsonTower_pair_finite_iff`). Under $\neg\operatorname{Finite}\langle p, g \rangle$:
     - $\neg\operatorname{Commute}(p, T_k)$ and $T_{k+1} \ne T_k^r$ for all $k \in \mathbb{N}$ and $r \in \mathbb{Z}$ (`arsonTower_not_commute`, `arsonTower_ne_pow_prev`);
     - every height $(p, T_k)$ is itself an infinite exponent-five pair, so the `BS5` 4-level / `85`-probe collision-freeness on $\mathcal{A}_3(p, T_k)$ propagates uniformly to every sliding window $[k, k + 3]$ along the infinite tower;
     - whenever $g \in N \trianglelefteq G$ (e.g. $g \in K(G)$), the quotient projection $\pi : G \to G/N$ maps $T_{k+1}$ to $\pi(p)^{e_k}$ for **every** $k \in \mathbb{N}$ (`arsonTower_quotient_eq`, because $\pi(T_1) = \pi(p)^{e_0}$ lies in the abelian subgroup $\langle \pi(p) \rangle$ and centralizes $\pi(p)^{e_1}$, inductively for all $k$), so $R_k = (p^{e_k})^{-1} T_{k+1} \in N$ (`arsonRes_mem_normal`) and any two heights with $\operatorname{arsonSym} k \ne \operatorname{arsonSym} m$ — including **every adjacent step $(k+1, k+2)$** — satisfy $T_{k+1} \ne T_{m+1}$ whenever $\pi(p)$ has order $5$ (`arsonTower_sep_of_diff_arsonSym`). Separation between non-adjacent heights with the **same** Aršon symbol ($\operatorname{arsonSym} k = \operatorname{arsonSym} m$, $k \ne m$) remains **open**; in a finite quotient (for example $C_5$ with $g = 1$, where $T_{k+1} = p^{e_k}$), the tower has finite range without forming a periodic cycle.
     - **Direct Lean 4 closure of the two 7-syllable 2-step tower centralizer orbits (`finite_pair_of_commute_1141144`, `finite_pair_of_commute_1142144`):** Setting $c = g^{-1}$, $T_1 = (p^{e_0})^g = c p^{e_0} c^{-1}$ and the 2-step tower element $T_2 = (p^{e_1})^{T_1} = c p^{-e_0} c^{-1} p^{e_1} c p^{e_0} c^{-1}$ is a 7-syllable alternating word starting and ending in $c^{\pm 1}$, belonging (modulo odd/even $\mathbb{F}_5^\times$ scaling and inversion for $5 \nmid e_0, e_1$) to canonical 7-syllable orbit **`1141144`** ($c p c^{-1} p c p^{-1} c^{-1}$, when $e_1 \equiv \pm e_0 \pmod 5$) or **`1142144`** ($c p c^{-1} p^2 c p^{-1} c^{-1}$, when $e_1 \equiv \pm 2 e_0 \pmod 5$). Vanishing of the 3-step residual $R_2 = (p^{e_2})^{-1} T_3 = 1$ (comparing $T_3 = (p^{e_2})^{T_2}$ against its base image $p^{e_2}$, equivalent to $[p, T_2] = 1$; whereas comparing two distinct 3-step branches $T_3(e) = T_3(e')$ with $e_2 = e_2'$ yields a longer $(\le 13)$-syllable centralizer word $T_2(e') T_2(e)^{-1}$) reduces to $[p, w] = 1$ for $w \in \{\mathtt{1141144}, \mathtt{1142144}\}$. Writing $r = c p c^{-1}$, these words are $r p^j r^{-1}$ ($j \in \{1, 2\}$); cubing $j = 2$ recovers $j = 1$, and `Burnside.Fibonacci.finite_pair` applied to $(p, r^{-1})$ followed by `Burnside.Single.adjacent` on $(p, c^{-1})$ proves $\operatorname{Finite}\langle p, c \rangle$ directly in Lean using standard axioms only.

### 1.2 Verbatim `#print axioms` record for `lean/AdianArsonAndResidualTowers.lean`

Checked locally against `research/burnside-5` at `1f81782e58e4fe7033af26a436119f9e48ba876f` via `(cd research/burnside-5 && lake env lean -j1 -DwarningAsError=true ../burnside-schreier/lean/AdianArsonAndResidualTowers.lean)`:

```text
'Burnside5.Burnside.AdianArsonAndResidualTowers.fifth_power_subword_hasSquare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.AdianArsonAndResidualTowers.squareFree_subword_fifth_power_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.AdianArsonAndResidualTowers.arson_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.AdianArsonAndResidualTowers.arson_prefix' depends on axioms: [propext]
'Burnside5.Burnside.AdianArsonAndResidualTowers.arson_adj_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.AdianArsonAndResidualTowers.arsonSym_ne_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.AdianArsonAndResidualTowers.adianNu_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.AdianArsonAndResidualTowers.isCubeFree_of_hasCubeB_false' depends on axioms: [propext, Quot.sound]
'Burnside5.Burnside.AdianArsonAndResidualTowers.u22_ne_v22_and_lengths' does not depend on any axioms
'Burnside5.Burnside.AdianArsonAndResidualTowers.u22_isCubeFree' depends on axioms: [propext, Quot.sound]
'Burnside5.Burnside.AdianArsonAndResidualTowers.v22_isCubeFree' depends on axioms: [propext, Quot.sound]
'Burnside5.Burnside.AdianArsonAndResidualTowers.u22_mul_v22_inv_free_fifth_powers' depends on axioms: [propext]
'Burnside5.Burnside.AdianArsonAndResidualTowers.u22_eq_v22_of_two_fifths' depends on axioms: [propext]
'Burnside5.Burnside.AdianArsonAndResidualTowers.u22_eq_v22_of_five' depends on axioms: [propext]
'Burnside5.Burnside.AdianArsonAndResidualTowers.u24_v24_cubeFree_and_ne' depends on axioms: [propext, Quot.sound]
'Burnside5.Burnside.AdianArsonAndResidualTowers.u24_mul_v24_inv_free_fifth_powers' depends on axioms: [propext]
'Burnside5.Burnside.AdianArsonAndResidualTowers.u24_eq_v24_of_two_fifths' depends on axioms: [propext]
'Burnside5.Burnside.AdianArsonAndResidualTowers.u24_eq_v24_of_five' depends on axioms: [propext]
'Burnside5.Burnside.AdianArsonAndResidualTowers.u28_v28_cubeFree_and_ne' depends on axioms: [propext, Quot.sound]
'Burnside5.Burnside.AdianArsonAndResidualTowers.u28_eq_v28_of_five' depends on axioms: [propext]
'Burnside5.Burnside.AdianArsonAndResidualTowers.no_torsionFree_central_cover_of_c5_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.AdianArsonAndResidualTowers.mid_descent_finite_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.AdianArsonAndResidualTowers.finite_of_uSeq_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.AdianArsonAndResidualTowers.infinite_imp_uSeq_ne_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.AdianArsonAndResidualTowers.uSeq_mem_lcs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.AdianArsonAndResidualTowers.uSeq_mem_K' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.AdianArsonAndResidualTowers.arsonExp_not_dvd_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.AdianArsonAndResidualTowers.arsonExp_mod5_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.AdianArsonAndResidualTowers.arsonTower_pair_finite_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.AdianArsonAndResidualTowers.arsonTower_not_commute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.AdianArsonAndResidualTowers.arsonTower_ne_pow_prev' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.AdianArsonAndResidualTowers.arsonTower_quotient_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.AdianArsonAndResidualTowers.arsonRes_mem_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.AdianArsonAndResidualTowers.arsonTower_sep_of_diff_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.AdianArsonAndResidualTowers.arsonTower_sep_of_diff_arsonSym' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.AdianArsonAndResidualTowers.finite_pair_of_commute_1141144' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.AdianArsonAndResidualTowers.finite_pair_of_commute_1142144' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

---

## 2. Exact $R(2,5)$ Census of Cube-Free / Square-Free Words, the $1{,}598{,}400$-Letter Aršon Kernel Subword, and 7-Syllable Centralizers (`BS23`)

**Status:** **`P, author only and C, author only`** ([`code/AdianArsonSequences.cpp`](../code/AdianArsonSequences.cpp); self-contained deterministic C++17 verifier using injective 128-bit `Key128` packing of all $34$ base-$5$ Havas–Wall–Wamsley coordinates — zero hash-collision approximation — verifying all $\binom{34}{2} = 561$ PC commutator relations from [`../burnside-5/Burnside5/Core/HWWData.lean`](../../burnside-5/Burnside5/Core/HWWData.lean)).

### 2.1 Exhaustive positive cube-free binary census on $\{x, y\}^+$ ($L \le 28$)

Evaluating all `345,911` positive cube-free binary words of length $0 \le L \le 28$ in $R(2,5)$ (`L <= 25` in default fast mode, `L <= 28` in `--full`):

| Length $L$ | Cube-free words at $L$ | Cumulative words ($\le L$) | Distinct images in $R(2,5)$ | New $R(2,5)$ collisions | Collision pair and status in ordinary $B(2,5)$ |
|---:|---:|---:|---:|---:|---|
| $0 \dots 21$ | — (`7,754` at $L=21$) | `24,629` | **`24,629`** | **`0`** | All `24,629` words unconditionally pairwise distinct in $B(2,5)$ |
| `22` | `11,320` | `35,949` | `35,948` | **`1`** | `(U22, V22)`: **equal in $B(2,5)$** (`6` fifth powers; uses only $(xy)^5, p^5$) |
| `23` | `16,502` | `52,451` | `52,450` | **`0`** | Extending `(U22, V22)` creates `(xy)^3` or `(yx)^3` on one side |
| `24` | `24,054` | `76,505` | `76,503` | **`1`** | `(U24, V24)`: **equal in $B(2,5)$** (`6` fifth powers; uses only $(xy)^5, p^5$) |
| `25` | `35,058` | `111,563` | `111,561` | **`0`** | — |
| `26` | `51,144` | `162,707` | `162,705` | **`0`** | — (`--full`) |
| `27` | `74,540` | `237,247` | `237,245` | **`0`** | — (`--full`) |
| `28` | `108,664` | `345,911` | `345,908` | **`1`** | `(U28, V28)`: **equal in $B(2,5)$** (`19` fifth powers of root length $\le 5$, `--full`) |

**Takeaway:** Through length $L = 28$ (`345,911` positive cube-free binary words), **zero** $R(2,5)$-collisions lie in the nontrivial residual $K \setminus \{1\}$: every single $R(2,5)$-collision (`U22 = V22`, `U24 = V24`, `U28 = V28`) is a genuine theorem of ordinary $B(2,5)$ (`BS22`), and all `43,046,722` prefixes of Adian's binary Aršon sequence $\nu(A_{16})$ (`1,594,324` prefixes of $\nu(A_{13})$ in default mode; `43,046,722` in `--full`) are **100% pairwise distinct in $R(2,5)$** (hence unconditionally pairwise distinct in $B(2,5)$ through length `43,046,721`).

### 2.2 Positive square-free ternary words on Adian's `VI.3.7` triple and the $1{,}598{,}400$-letter Aršon kernel subword

Let $a_1 = y x y^{-1}$, $a_2 = y^2 x y^{-2}$, $a_3 = y^4 x y^{-4}$ be Adian's `VI.3.7` generator triple inside the index-$5$ normal closure $M = \langle x^{\langle y \rangle} \rangle \trianglelefteq B(2,5)$ (whose image $M_R$ in $R(2,5)$ has order $5^{33}$, while the three selected conjugates generate a subgroup $H_3 = \langle a_1, a_2, a_3 \rangle \le M$ whose image in $R(2,5)$ has order $5^{31}$), and let $\tau : \{0, 1, 2\}^* \to B(2,5)$ evaluate $(0, 1, 2) \mapsto (a_1, a_2, a_3)$:

1. **Exhaustive short positive square-free ternary census (`0` collisions through $L = 44$):**
   - Default mode ($0 \le L \le 32$): all **`250,564`** positive square-free ternary words map to **`250,564` pairwise distinct elements of $R(2,5)$** (`0` collisions).
   - `--full` mode ($0 \le L \le 44$): all **`5,999,542`** positive square-free ternary words map to **`5,999,542` pairwise distinct elements of $R(2,5)$** (`0` collisions), hence are **unconditionally pairwise distinct in $B(2,5)$**.
2. **Discovery of an explicit positive square-free contiguous Aršon subword in $K(B(2,5))$:**
   - Because $R(2,5)$ is a group and $\tau$ is a monoid homomorphism, for any $0 \le i < j \le 3^n$,
     $$
     \tau\bigl(A_{n+1}[i \dots j - 1]\bigr) = 1 \text{ in } R(2,5)
     \;\Longleftrightarrow\;
     \tau\bigl(A_{n+1}[0 \dots i - 1]\bigr) = \tau\bigl(A_{n+1}[0 \dots j - 1]\bigr) \text{ in } R(2,5).
     $$
     Sorting all $3^{15} + 1 = 14{,}348{,}908$ exact `Key128` prefix images of $A_{16}$ (`arson 15`) therefore inspects **all $\binom{14,348,908}{2} = 102{,}945{,}573{,}221{,}778$ ($\approx 102.9$ trillion) contiguous subwords of $A_{16}$** simultaneously (with every colliding `Key128` value verified to have multiplicity at most $2$):

| Sequence / Range | Prefixes | Distinct in $R(2,5)$ | Colliding pairs | Earliest $[i, j]$ | Exact minimum gap $j - i$ |
|---|---:|---:|---:|---|---:|
| $\nu(A_{13})$ (default) | `1,594,324` | `1,594,324` | **`0`** | — | — |
| $\nu(A_{16})$ (`--full`) | `43,046,722` | `43,046,722` | **`0`** | — | — |
| $\tau(A_{14})$ ($3^{13}$, default) | `1,594,324` | `1,594,324` | **`0`** | — | — |
| $\tau(A_{15}[0 \dots 2{,}400{,}000])$ (default) | `2,400,001` | `2,399,973` | **`28`** | **`[773,091, 2,371,491]`** | **`1,598,400`** |
| $\tau(A_{16})$ ($3^{15}$, `--full`) | `14,348,908` | `14,347,490` | **`1,418`** | **`[773,091, 2,371,491]`** | **`1,598,400`** |

   - **Recursive $3$-block balance and $27$-symbol ($3^3$) block alignment:** Consecutive prefixes of $\tau(A_{n+1})$ are deterministic, dependent group-walk steps rather than uniform samples. Every $3$-block of Aršon's substitution (`012`, `120`, `201`, `210`, `021`, `102`) is a permutation of `{0, 1, 2}` (abelianization weight $(1, 1, 1)$), and alternating odd/even mirror blocks cancel lower central layers recursively. Both endpoints of the earliest collision are exact multiples of $27 = 3^3$:
     $$
     773{,}091 = 27 \times 28{,}633 = \mathtt{1110021111000}_3,
     \qquad
     2{,}371{,}491 = 27 \times 87{,}833 = \mathtt{11110111002000}_3,
     $$
     with exact length
     $$
     1{,}598{,}400 = 2{,}371{,}491 - 773{,}091 = 2^6 \cdot 3^3 \cdot 5^2 \cdot 37 = \mathtt{10000012121000}_3
     $$
     (just $4{,}077$ symbols beyond $3^{13} = 1{,}594{,}323$). Moreover, the next aligned $27$-symbol ($3^3$) block matches identically (`A[773,091 + t] = A[2,371,491 + t]` for $t = 0, \dots, 26$, diverging at $t = 27$), producing the cluster of $27 + 1 = 28$ consecutive prefix collisions `[773,091 + t, 2,371,491 + t]`.
   - Direct left-to-right multiplication from `1` in [`code/AdianArsonSequences.cpp`](../code/AdianArsonSequences.cpp) verifies in default fast mode that the contiguous positive square-free subword
     $$
     S_{\min} = A_{15}[773{,}091 \dots 2{,}371{,}490] \in \{0, 1, 2\}^{1,598,400}
     $$
     has **all $34$ Havas–Wall–Wamsley coordinates equal to $0$** ($\tau(S_{\min}) = 1 \in R(2,5)$). Thus **$\tau(S_{\min})$ is an explicit pure positive square-free element of the finite residual $K = \ker(B(2,5) \to R(2,5))$**, and `1,598,400` is the exact minimum length of any contiguous subword of $A_{16}$ lying in $K$. Because $S_{\min}$ is square-free on `{0, 1, 2}`, by `squareFree_subword_fifth_power_lt` it contains strictly less than $2/5$ of any fifth power in `{a_1, a_2, a_3}^*$; whether ambient `{x, y}` cancellations reduce $\tau(S_{\min})$ to $1$ in ordinary $B(2,5)$ remains **open**.

### 2.3 Seven-syllable alternating centralizer census on $\langle p, c \rangle$ (`528` canonical orbits)

Extending `Burnside-Range` Lemma 3 and `BS5` (which closed all $\le 5$-syllable alternating centralizer words $w(p, c)$ starting and ending in $c^{\ne 0}$ and centralizing $p$ in an infinite exponent-five pair $\langle p, c \rangle$) to 7-syllable $c$-outer words $c^{i_1} p^{j_1} c^{i_2} p^{j_2} c^{i_3} p^{j_3} c^{i_4}$ ($i_r, j_r \in \{1, 2, 3, 4\}$, decoded with `side = 1` so both outside syllables use $c$, regression-tested via `decode_alt("1141144") == {2, 0, 3, 0, 2, 1, 3}`):

- Modulo odd/even $\mathbb{F}_5^\times$ scaling and word inversion, the $4^7 = 16{,}384$ $c$-outer words partition into **exactly `528` canonical orbits** (represented by their lexicographically minimal `11abcde` code).
- **The two 2-step Aršon-tower orbits (`1141144` and `1142144`) are closed unconditionally in Lean 4 (`BS22`):** Because $1 + 4 + 1 + 4 = 10 \equiv 0 \pmod 5$, mapping $(p, c)$ to a basis of $C_5 \times C_5$ sends $\langle p, w \rangle$ to $\langle p \rangle$ of index $5$, so index `1` over $\langle p, w \rangle$ is impossible and both orbits hit the `1,200,000`-coset cap under bounded coset enumeration; however, `finite_pair_of_commute_1141144` and `finite_pair_of_commute_1142144` (§1.1.4) prove $\operatorname{Finite}\langle p, c \rangle$ directly in Lean 4 using standard axioms only.
- **Full `528`-orbit bounded coset-enumeration census (`--full`):**
  - Stage 1 (`2`-generator `{p, c}`, `17` primitive roots $|r| \le 4$, cap `400,000` cosets): closes **`86 / 528`** orbits to finite index over $\langle p, w \rangle$ (`34 / 528` at `cap = 4,000` in default fast mode; since $p^5 = w^5 = [p, w] = 1$ implies $|\langle p, w \rangle| \le 25$, any finite index over $\langle p, w \rangle$ forces $|\langle p, c \rangle| < \infty$).
  - Stage 2 (`3`-generator `{p, c, w}` Tietze presentation adding `29` primitive roots $|u(p, c, w)| \le 3$, cap `1,200,000` cosets): closes **`29`** additional orbits, bringing bounded coset enumeration to **`115 / 528` (`21.78%`)**, with **`413` orbits hitting the `1,200,000`-coset cap** (`411` remaining open after the two Lean-proved orbits `1141144` and `1142144`).

---

## 3. Exact Build and Replay Instructions

From `research/burnside-schreier` (after `scripts/packages.sh research/burnside-5`), keeping assertions enabled (do not pass `-DNDEBUG`):

```sh
(cd ../burnside-5 && lake build --wfail Burnside5.Core.Depth Burnside5.Core.Single Mathlib.Data.Fin.Basic Mathlib.GroupTheory.OrderOfElement)
(cd ../burnside-5 && lake env lean -j1 -DwarningAsError=true ../burnside-schreier/lean/AdianArsonAndResidualTowers.lean)
SCRATCH_BIN="$(mktemp -d)"
c++ -O3 -std=c++17 -pthread -Wall -Wextra -Werror code/AdianArsonSequences.cpp -o "$SCRATCH_BIN/AdianArsonSequences"
"$SCRATCH_BIN/AdianArsonSequences"
# "$SCRATCH_BIN/AdianArsonSequences" --full   # optional (~71s on 24 threads): L<=28 cube-free, L<=44 square-free, A_16, 1.2M 7-syl census
rm -rf "$SCRATCH_BIN"
```

---

## References

- S. I. Adian, *The Burnside Problem and Identities in Groups*, Ergebnisse der Mathematik und ihrer Grenzgebiete, Vol. 95, Springer-Verlag, Berlin–Heidelberg–New York, 1979 (translated from the 1975 Russian edition by J. Lennox and J. Wiegold).
- S. E. Aršon, "Proof of the existence of asymmetric infinite sequences" (Russian), *Mat. Sb. (N.S.)* **2(44)** (1937), 769–779.
- G. Havas, G. E. Wall, and J. W. Wamsley, "The two generator restricted Burnside group of exponent five", *Bull. Austral. Math. Soc.* **10** (1974), 459–470.
