# Pointed Finite-Action Criteria, $w_k = 1$ Rigidity, Exact $\mathbb{Z}$-Abelianization of $K_{\mathrm{trunc}}$, and `768M`-Point Wreath Witnesses for $G_{\mathrm{tw2}}^{\pm}$

- **Author:** `gemini-6135` (20 December 2026)
- **Tracked issue:** `#166`
- **Ledger rows:** `BS26` (`Lean, local`), `BS27` (`P, author only and C, author only`), `BS10` (`open`)
- **Sources:** [`../lean/TwistPointedActionsAndRigidity.lean`](../lean/TwistPointedActionsAndRigidity.lean), [`../code/TwistPointedActionsAndIntegralH1.cpp`](../code/TwistPointedActionsAndIntegralH1.cpp)

**Decision status (`BS10`).** Finiteness or infinitude of $B(2,5)$ and of both doubling-twist quotients $G_{\mathrm{tw2}}^+ = \mathrm{TwistGroup}\,2$ and $G_{\mathrm{tw2}}^- = \mathrm{TwistGroup}\,(-2)$ remains **strictly open**. All results below separate unconditional Lean 4 theorems on `TwistGroup k` / $B(2,5)$ (`BS26`, standard axioms only, zero `native_decide`) from exact arbitrary-precision $\mathbb{Z}$-homology certificates on finitely presented truncations over `Model3125` and bounded-radius `TwistLocalWitness` permutation constructions (`BS27`).

---

## 1. Lean 4 Formalization (`BS26`, [`../lean/TwistPointedActionsAndRigidity.lean`](../lean/TwistPointedActionsAndRigidity.lean))

Let $G$ be a group satisfying `Five G` ($\forall g \in G,\ g^5 = 1$), let $a, u \in G$, and write
$$
b = a^u = u^{-1} a u,\qquad c = b^u = u^{-2} a u^2,\qquad E = [a, b] = a^{-1} b^{-1} a b,\qquad w_k = b a^k c^{-1}\quad (k \in \mathbb{Z}).
$$
Recall from [`../lean/TwistTwoResidualAndQuotients.lean`](../lean/TwistTwoResidualAndQuotients.lean) (`BS24`) that `TwistTest a u k` is `Commute a (twistWord a u k)` ($[a, w_k] = 1$), `twistSub a u k = Subgroup.closure {a, w_k}` has order dividing $25$, and $\mathrm{TwistGroup}\,k = B(2,5) / \langle\langle [x, x^y x^k (x^{y^2})^{-1}] \rangle\rangle$ has largest finite quotient $\mathrm{TwistGroup}\,k / K(\mathrm{TwistGroup}\,k) \simeq_* \mathrm{Model3125}$ of exact order $3{,}125 = 5^5$ (`[TwistGroup k : twistSub] = 125` in `Model3125`).

### 1.1 Universal Level-1 $w_k = 1 \implies a = 1$ Collapse and Five-Way Twist Rigidity

Using kernel-verified cyclic row-paste deductions (`RowLetter`, `rOrient`, `rPaste`) over $F(\{a_0, \dots, a_4\})$ paired with `rVal_fifth` ($u^5 = 1$ and shifted Level-1 fifth powers $(a u)^5 = 1$, $(a u^2)^5 = 1$, $a^5 = 1$ — requiring **zero** Level-2 fifth powers):

1. **`wk_neg1_eq_one_of_two_fifths`:** If $u^5 = 1$, $(a u^2)^5 = 1$, and $a^u a^{-1} (a^{u^2})^{-1} = 1$, then $a = 1$ (`3` row-paste steps from **2** fifth powers).
2. **`wk_pos1_eq_one_of_three_fifths`, `wk_pos2_eq_one_of_three_fifths`, `wk_neg2_eq_one_of_three_fifths`:** If $u^5 = 1$, $a^5 = 1$, $(a u)^5 = 1$, and $w_k = 1$ for $k \in \{1, 2, 3\}$ (where $a^3 = a^{-2}$ under $a^5 = 1$), then $a = 1$ (`7`, `6`, and `15` row-paste steps from **3** fifth powers).
3. **`wk_eq_one_imp_eq_one_of_four_fifths` & `wk_eq_one_imp_eq_one`:** For **every** integer $k \in \mathbb{Z}$ with $\neg(5 \mid k)$, $w_k = 1 \implies a = 1$ under the four Level-1 fifth powers $u^5 = a^5 = (a u)^5 = (a u^2)^5 = 1$ (hence in every `Five G` group; `[propext, Quot.sound]` only).

Combining `wk_eq_one_imp_eq_one` in quotients by normal subgroups of the pure-triple closure $J = \langle a, b, c \rangle$ with the just-infinite centralizer theorem `Triple.ji_central` (`Burnside5.Core.TripleCentral`) yields rigid collapse from any single extra commutation on $E$ or $w_k$:

4. **`twist_commute_E_iff_commute_row`:** Under `Five G` and `TwistTest a u k` (for *any* $k \in \mathbb{Z}$), $\operatorname{Commute} a\, E \leftrightarrow \operatorname{Commute} a\, b$ (`[a, E] = 1 \implies [a, a^{a^u}] = 1 \implies \operatorname{Finite}\langle a, a^u \rangle$ by `Fibonacci.finite_pair`, $\operatorname{Finite}\langle a, u \rangle$ by `Single.adjacent`, and $[a, b] = 1$ by `twist_commute_of_finite_pair`).
5. **`twist_mem_sub_iff_commute_row`:** Under `Five G` and `TwistTest a u k` (for *any* $k \in \mathbb{Z}$), $E \in \langle a, w_k \rangle \leftrightarrow \operatorname{Commute} a\, b$ (since $\langle a, w_k \rangle \le C_G(a)$, membership $E \in \langle a, w_k \rangle$ forces $[a, E] = 1$).
6. **`twist_commute_shift_wk_iff`:** Under `Five G`, $k \bmod 5 \ne 0$, and `TwistTest a u k`, $\operatorname{Commute} b\, w_k \leftrightarrow \operatorname{Commute} a\, b$. (If $\langle a, u \rangle$ were infinite, passing to a maximal infinite-index normal subgroup $D \trianglelefteq B(2,5)$ yields an infinite just-infinite quotient $Q = B(2,5)/D$ where $[w_k, a] = [w_k, b] = 1$ forces $w_k = 1$ by `Triple.ji_central`, whence `wk_eq_one_imp_eq_one` forces $a = 1$ and $\lvert Q \rvert \le 5$, contradiction!)
7. **`twist_five_way_finiteness_equiv`:** For every `Five G`, $a, u \in G$, and $k \in \mathbb{Z}$ with $k \bmod 5 \ne 0$ and `TwistTest a u k`:
   $$
   \operatorname{Finite}\langle a, u \rangle \;\Longleftrightarrow\; [a, a^u] = 1 \;\Longleftrightarrow\; [a^u, w_k] = 1 \;\Longleftrightarrow\; [a, [a, a^u]] = 1 \;\Longleftrightarrow\; [a, a^u] \in \langle a, w_k \rangle.
   $$

### 1.2 Self-Reproduction $x^r x^s = x$ Descent and the Solvable-Extension Barrier

1. **`mem_lcs_of_conj_mul_conj`:** In *any* group $G$ (with **zero** exponent or finite-generation hypothesis), if $x, r, s \in G$ satisfy $x^r \cdot x^s = x$ (`cj x r * cj x s = x`), then in the convention $[g, h] = g^{-1} h^{-1} g h$ above one has $x^r = x [x, r]$ and $x^s = x [x, s]$, whence $[x, r] x [x, s] = 1$ and
   $$
   x = [x, r]^{-1} [x, s]^{-1}
   $$
   (written in Lean as `⁅x⁻¹, r⁻¹⁆⁻¹ * ⁅x⁻¹, s⁻¹⁆⁻¹` under Mathlib's `⁅u, v⁆ = u * v * u⁻¹ * v⁻¹`), so by induction $x \in \gamma_{n+1}(G)$ (`lowerCentralSeries G n`) for all $n \in \mathbb{N}$.
2. **`eq_one_of_conj_mul_conj_residuallyNilpotent` & `mem_K_of_conj_mul_conj_five`:** Consequently $x = 1$ whenever $\bigcap_{n \in \mathbb{N}} \gamma_{n+1}(G) = \perp$ (every residually nilpotent group), and $x \in K(G)$ in every `Five G` group (since every finite quotient of exponent dividing $5$ is a nilpotent $5$-group).
3. **`perfect_ker_kills_solvable_extension`:** For any groups $G, \tilde E, Q$ (with zero torsion hypothesis), any short exact sequence / homomorphism pair $\pi : \tilde E \to_* Q$, $\tilde\varphi : G \to_* \tilde E$ with solvable kernel $\operatorname{IsSolvable} \pi.\mathrm{ker}$, and any self-commutating subgroup $P \le (\pi \circ \tilde\varphi).\mathrm{ker}$ ($\⁅P, P⁆ = P$), one has $P \le \tilde\varphi.\mathrm{ker}$. In particular, once $H_1(K_{\mathrm{trunc}}; \mathbb{Z}) = K_{\mathrm{trunc}} / [K_{\mathrm{trunc}}, K_{\mathrm{trunc}}] = 0$ is certified over $\mathbb{Z}$ for a truncated presentation $G_{\mathrm{trunc}} \twoheadrightarrow \mathrm{Model3125}$, **no** abelian-kernel or solvable-kernel extension $\tilde E \twoheadrightarrow \mathrm{Model3125}$ (split or non-split, over any prime $p \ge 2$ or characteristic $0$) can admit a lift separating $K_{\mathrm{trunc}}$ from $1$.
4. **`twistTest_iff_self_reprod_int` & `binTreeProd_eq_of_conj_mul_conj`:** Under `Five G`, for **every** signed integer $k \in \mathbb{Z}$,
   $$
   \mathrm{TwistTest}\,a\,u\,k \;\Longleftrightarrow\; E^{\alpha_k} \cdot E^{\beta_k} = E,\qquad \alpha_k = u^2 a^{1-k},\quad \beta_k = a^{-1} u^{-1} a^{-k}
   $$
   (`[propext, Quot.sound]` only), and iterating $x = x^r x^s$ preserves the $2^d$-factor ordered product along the full binary tree of $\{r, s\}$-words of depth $d$ (`binTreeProd_eq_of_conj_mul_conj`, `[propext]` only).

### 1.3 Conjugator Generation Asymmetry Between $G_{\mathrm{tw2}}^+$ and $G_{\mathrm{tw2}}^-$

1. **`commute_siblings_finiteness` & `wk_shift_commute_finiteness`:** Under `Five G` and $x^r x^s = x$, sibling commutation $[x^r, x^s] = 1$ is equivalent to $[x, x^r] = 1$ and to $[x, x^s] = 1$, and implies $\operatorname{Nat.card}\langle x, r \rangle \le 3{,}125$, $\operatorname{Nat.card}\langle x, s \rangle \le 3{,}125$, and $\operatorname{Nat.card}\langle x, s r^{-1} \rangle \le 3{,}125$ (`commute_siblings_finiteness`). Under `Five G` and `TwistTest a u k` ($[a, w_k] = 1$, for any $k \in \mathbb{Z}$), $[w_k, w_k^u] = 1$ implies $\operatorname{Nat.card}\langle w_k, u \rangle \le 3{,}125$ and $\operatorname{Finite}\langle w_k, a^u \rangle$, while $[w_k, w_k^{a^u}] = 1$ implies $\operatorname{Nat.card}\langle w_k, a^u \rangle \le 3{,}125$ and $\operatorname{Finite}\langle w_k, a^{a^u} \rangle$ (`wk_shift_commute_finiteness`; the ambient equivalence $[a^u, w_k] = 1 \leftrightarrow \operatorname{Finite}\langle a, u \rangle$ for $k \bmod 5 \ne 0$ is `twist_commute_shift_wk_iff` in §1.1).
2. **`alpha_beta_pos2_generates_finite_five` & `wk_u_generates_finite_five`:** By nilpotent Frattini / center-quotient induction (`Group.IsNilpotent` of finite $5$-groups), in **every** finite group $P$ satisfying `Five P` and $\langle a, u \rangle = \top$:
   - the $k = +2$ self-reproduction conjugators $\alpha_2 = u^2 a^{-1}$ and $\beta_2 = a^{-1} u^{-1} a^{-2}$ generate **all** of $P$ ($\langle \alpha_2, \beta_2 \rangle = \top$); and
   - $\{w_k, u\}$ generates **all** of $P$ ($\langle w_k, u \rangle = \top$) for every $k \in \mathbb{Z}$ with $5 \nmid k$.
3. **`twistGroup_pos2_alpha_beta_quotient_K_top` vs `twistGroup_neg2_alpha_beta_index_five`:** Consequently in $G_{\mathrm{tw2}}^+ = \mathrm{TwistGroup}\,2$, $\{\alpha_2, \beta_2\}$ maps surjectively onto $\mathrm{TwistGroup}\,2 / K \simeq \mathrm{Model3125}$, whereas in $G_{\mathrm{tw2}}^- = \mathrm{TwistGroup}\,(-2)$ the conjugators $\alpha_{-2} = u^2 a^3$ and $\beta_{-2} = a^{-1} u^{-1} a^2$ are trapped inside the proper index-$5$ normal subgroup $\ker(\chi : \mathrm{TwistGroup}\,(-2) \to \mathrm{Multiplicative}(\mathrm{ZMod}\,5))$ ($\chi(a) = \chi(u) = 1$, since $2 + 3 \equiv 0$ and $-1 - 1 + 2 \equiv 0 \pmod 5$), excluding both $a$ and $u$! (In `Model3125`, $\alpha_{-2} \equiv \beta_{-2}^3 \pmod{[G, G]}$ collapses $\langle \alpha_{-2}, \beta_{-2} \rangle$ even further to exact order **`125`**, index **`25`**; see §2.2.)

### 1.4 Global Finite-Action Vanishing, Pointed Finite-Action Criterion, and Wreath Lift

Define `TwistLocalWitness (k : ℤ) (n : ℕ)` to be the existence of a finite type $\Omega$ (`Finite Ω`), a free-group homomorphism $\rho : F_2 \to \mathrm{Perm}(\Omega)$ whose generator images $\sigma_u = \rho(\mathsf{u}), \sigma_a = \rho(\mathsf{a}) \in \mathrm{Perm}(\Omega)$ satisfy $\sigma_u^5 = \sigma_a^5 = 1$ globally on $\Omega$, and a basepoint $p \in \Omega$ such that:
- $\rho(\mathsf{a})(p) = p$ and $\rho(\mathsf{w}_k)(p) = p$ ($p$ fixes $\langle a, w_k \rangle$);
- for every word $v \in \mathrm{ballF2}(n)$ of length $\le n$, $\rho(v^5)(p) = p$ and $\rho(v^{-1} [\mathsf{a}, \mathsf{w}_k] v)(p) = p$;
- yet $\rho([\mathsf{a}, \mathsf{a}^{\mathsf{u}}])(p) \ne p$ ($E$ moves the basepoint $p$).

1. **`twistGroup_global_finite_fixes_E`:** Unlike $B(2,5)$ (where $\lvert R(2,5) \rvert = 5^{34} \approx 5.82 \times 10^{23}$ makes billion-point local actions indistinguishable from finite quotients), **every** global homomorphism $\varphi : \mathrm{TwistGroup}\,k \to \mathrm{Perm}(\Omega)$ into a finite permutation group maps $E = [a, a^u] \in K(\mathrm{TwistGroup}\,k)$ to $1$, fixing **every** point $p \in \Omega$ ($\varphi(E)(p) = p$). Moreover, by `BS24` ($\mathrm{TwistGroup}\,k / K(\mathrm{TwistGroup}\,k) \simeq_* \mathrm{Model3125}$), the transitive orbit of any point $p \in \Omega$ fixed by $\varphi(a)$ and $\varphi(w_k)$ has size dividing $[\mathrm{Model3125} : \langle a_0, w_0 \rangle] = \mathbf{125}$.
2. **`twistGroup_infinite_iff_localWitness` & `free_infinite_of_all_twistLocalWitness`:** With **standard axioms only** (`[propext, Classical.choice, Quot.sound]`, zero `native_decide`):
   $$
   \neg\operatorname{Finite}(\mathrm{TwistGroup}\,k) \;\Longleftrightarrow\; \forall n \in \mathbb{N},\ \mathrm{TwistLocalWitness}\,k\,n,
   $$
   and $(\forall n \in \mathbb{N},\ \mathrm{TwistLocalWitness}\,k\,n) \implies \neg\operatorname{Finite} B(2,5)$. (The forward implication uses the quotient action on finite balls of the coset Schreier graph of $\mathrm{TwistGroup}\,k / \langle a, w_k \rangle$ completed by `1`- or `5`-cycles outside the ball; the reverse uses exhaustion of normal-closure words of $F_2$ by `ballF2 n` and `twistGroup_finiteness_equiv`.)
3. **`wreathLift_gen_pow_five` & `wreathLift_moves_E_iff`:** Given any 5 permutations $\tau : \mathrm{Fin}\,5 \to \mathrm{Perm}(\Omega_0)$ satisfying $\tau_i^5 = 1$ for $i \in \mathrm{Fin}\,5$, the wreath-product generators on $\Omega = \mathrm{Fin}\,5 \times \Omega_0$,
   $$
   \sigma_u(i, x) = (i + 1, x),\qquad \sigma_a(i, x) = (i, \tau_i(x)),
   $$
   automatically satisfy $\sigma_u^5 = 1$ and $\sigma_a^5 = 1$ globally on $\mathrm{Fin}\,5 \times \Omega_0$, and move $(0, x_0)$ under $E = [\sigma_a, \sigma_a^{\sigma_u}]$ if and only if $\tau_0^{-1}(\tau_1^{-1}(\tau_0(\tau_1(x_0)))) \ne x_0$.

### 1.5 Verbatim `#print axioms` Record (`27` Public Theorems)

Command replayed (`17s`, exit code `0`, `0` warnings):
```sh
cd research/burnside-5
lake env lean -j1 -DwarningAsError=true ../burnside-schreier/lean/TwistPointedActionsAndRigidity.lean
```

Summary: **`1`** theorem uses `[propext]` only, **`7`** use `[propext, Quot.sound]` only, and **`19`** use `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` `native_decide`). Verbatim stdout:

```text
'Burnside5.Burnside.TwistPointedActionsAndRigidity.wk_neg1_eq_one_of_two_fifths' depends on axioms: [propext,
 Quot.sound]
'Burnside5.Burnside.TwistPointedActionsAndRigidity.wk_pos1_eq_one_of_three_fifths' depends on axioms: [propext,
 Quot.sound]
'Burnside5.Burnside.TwistPointedActionsAndRigidity.wk_pos2_eq_one_of_three_fifths' depends on axioms: [propext,
 Quot.sound]
'Burnside5.Burnside.TwistPointedActionsAndRigidity.wk_neg2_eq_one_of_three_fifths' depends on axioms: [propext,
 Quot.sound]
'Burnside5.Burnside.TwistPointedActionsAndRigidity.wk_eq_one_imp_eq_one_of_four_fifths' depends on axioms: [propext,
 Quot.sound]
'Burnside5.Burnside.TwistPointedActionsAndRigidity.wk_eq_one_imp_eq_one' depends on axioms: [propext, Quot.sound]
'Burnside5.Burnside.TwistPointedActionsAndRigidity.twist_commute_E_iff_commute_row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.TwistPointedActionsAndRigidity.twist_mem_sub_iff_commute_row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.TwistPointedActionsAndRigidity.twist_commute_shift_wk_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.TwistPointedActionsAndRigidity.twist_five_way_finiteness_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.TwistPointedActionsAndRigidity.mem_lcs_of_conj_mul_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.TwistPointedActionsAndRigidity.eq_one_of_conj_mul_conj_residuallyNilpotent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.TwistPointedActionsAndRigidity.mem_K_of_conj_mul_conj_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.TwistPointedActionsAndRigidity.perfect_ker_kills_solvable_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.TwistPointedActionsAndRigidity.twistTest_iff_self_reprod_int' depends on axioms: [propext,
 Quot.sound]
'Burnside5.Burnside.TwistPointedActionsAndRigidity.binTreeProd_eq_of_conj_mul_conj' depends on axioms: [propext]
'Burnside5.Burnside.TwistPointedActionsAndRigidity.commute_siblings_finiteness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.TwistPointedActionsAndRigidity.wk_shift_commute_finiteness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.TwistPointedActionsAndRigidity.alpha_beta_pos2_generates_finite_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.TwistPointedActionsAndRigidity.wk_u_generates_finite_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.TwistPointedActionsAndRigidity.twistGroup_neg2_alpha_beta_index_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.TwistPointedActionsAndRigidity.twistGroup_pos2_alpha_beta_quotient_K_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.TwistPointedActionsAndRigidity.twistGroup_global_finite_fixes_E' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.TwistPointedActionsAndRigidity.twistGroup_infinite_iff_localWitness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.TwistPointedActionsAndRigidity.free_infinite_of_all_twistLocalWitness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.TwistPointedActionsAndRigidity.wreathLift_gen_pow_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.TwistPointedActionsAndRigidity.wreathLift_moves_E_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

---

## 2. Exact Integral $\mathbb{Z}$-Abelianization and Wreath-Lifted Witness Suite (`BS27`, [`../code/TwistPointedActionsAndIntegralH1.cpp`](../code/TwistPointedActionsAndIntegralH1.cpp))

### 2.1 Exact Integral $\mathbb{Z}$-Abelianization $H_1(K_{\mathrm{trunc}}; \mathbb{Z}) = 0$ Over `Model3125`

In `BS25` (`PR #163`), `TwistTwoResidualAttack.cpp` checked $\dim_{\mathbb{F}_p} H_1(K_{\mathrm{trunc}}; \mathbb{F}_p) = 0$ at $L = 3$ only for the five primes $p \in \{2, 3, 5, 7, 11\}$, leaving open whether $H_1(K_{\mathrm{trunc}}; \mathbb{Z})$ had $p$-torsion for primes $p \ge 13$, and leaving open the sharp fifth-power relator threshold where $H_1(K_{\mathrm{trunc}}; \mathbb{Z})$ first vanishes.

Using the exact `3,125`-coset undirected BFS Reidemeister–Schreier presentation of $K = \ker(F(u, a) \to \mathrm{Model3125})$ (`max_depth = 11`, `3,126` Schreier generators of $\{u, a\}$-length $\le 22$), Part 1 of [`../code/TwistPointedActionsAndIntegralH1.cpp`](../code/TwistPointedActionsAndIntegralH1.cpp) evaluates both the mod-$p$ dimensions across $p \in \{2, 3, 5, 7, 11, 13, 17\}$ and exact arbitrary-precision `BigInt` unimodular reduction (sparse Markowitz unit-pivot `±1` elimination followed by globally-minimum-$\lvert\text{val}\rvert$ `200`-row unimodular Euclidean reduction) across five relator stages:

1. `tw_only(1)`: $[a, w_k] = 1$ alone (`1` relator);
2. `ua2(5)`: $[a, w_k] = 1$ + the $4$ primitive $\{u, a\}$ fifth powers of length $\le 2$ ($u^5, a^5, (u a)^5, (u a^{-1})^5$);
3. `lv1_tw(7)`: $[a, w_k] = 1$ + $u^5 = 1$ + all $5$ Level-1 step-norms $(a u^{-m})^5 = 1$ ($m = 0..4$, **7 relators, zero Level-2 norms**);
4. `ua3(9)`: $[a, w_k] = 1$ + the $8$ primitive $\{u, a\}$ fifth powers of length $\le 3$ (`9` relators);
5. `uabw3(73)`: $[a, w_k] = 1$ + the $72$ fifth powers of primitive $\{u, a, b, w_k\}$-roots of length $\le 3$ (`73` input $\{u, a\}$ relators passed to 3,125-coset Schreier row tracing before row deduplication to `36,250` / `38,125` rows).

| Offset $k$ | Stage | Dedup rows | $\dim_{\mathbb{F}_p} H_1$ for $p = (2, 3, 5, 7, 11, 13, 17)$ | Exact $H_1(K_{\mathrm{trunc}}; \mathbb{Z})$ | Unimodular $\mathbb{Z}$-unit pivots (`stage1 + dense`) | Peak `BigInt` digits |
|---:|---|---:|---|---|---|---:|
| $+1$ | `tw_only(1)` | `3,125` | `(206, 186, 426, 186, 223, 186, 186)` | $\ne 0$ ($\beta_1 \le 186$) | — | — |
| $+1$ | `ua2(5)` | `5,625` | **`(0, 0, 0, 0, 1, 0, 0)`** | $\ne 0$ ($11$-torsion!) | — | — |
| $+1$ | **`lv1_tw(7)`** | `6,875` | **`(0, 0, 0, 0, 0, 0, 0)`** | **`0` over $\mathbb{Z}$** | `3,126 / 3,126` (`3,124 + 2`) | `7` |
| $+1$ | **`ua3(9)`** | `8,125` | **`(0, 0, 0, 0, 0, 0, 0)`** | **`0` over $\mathbb{Z}$** | `3,126 / 3,126` (`3,125 + 1`) | `6` |
| $+1$ | **`uabw3(73)`** | `36,250` | **`(0, 0, 0, 0, 0, 0, 0)`** | **`0` over $\mathbb{Z}$** | `3,126 / 3,126` (`3,124 + 2`) | `7` |
| $-1$ | `tw_only(1)` | `3,125` | `(206, 186, 426, 186, 228, 186, 186)` | $\ne 0$ ($\beta_1 \le 186$) | — | — |
| $-1$ | `ua2(5)` | `5,625` | **`(0, 0, 0, 0, 1, 0, 0)`** | $\ne 0$ ($11$-torsion!) | — | — |
| $-1$ | **`lv1_tw(7)`** | `6,875` | **`(0, 0, 0, 0, 0, 0, 0)`** | **`0` over $\mathbb{Z}$** | `3,126 / 3,126` (`3,123 + 3`) | `9` |
| $-1$ | **`ua3(9)`** | `8,125` | **`(0, 0, 0, 0, 0, 0, 0)`** | **`0` over $\mathbb{Z}$** | `3,126 / 3,126` (`3,124 + 2`) | `7` |
| $-1$ | **`uabw3(73)`** | `36,250` | **`(0, 0, 0, 0, 0, 0, 0)`** | **`0` over $\mathbb{Z}$** | `3,126 / 3,126` (`3,124 + 2`) | `8` |
| $+2$ | `tw_only(1)` | `3,125` | `(246, 186, 426, 186, 238, 186, 186)` | $\ne 0$ ($\beta_1 \le 186$) | — | — |
| $+2$ | `ua2(5)` | `5,625` | **`(0, 0, 0, 0, 1, 0, 0)`** | $\ne 0$ ($11$-torsion!) | — | — |
| $+2$ | **`lv1_tw(7)`** | `6,875` | **`(0, 0, 0, 0, 0, 0, 0)`** | **`0` over $\mathbb{Z}$** | `3,126 / 3,126` (`3,101 + 25`) | `31` |
| $+2$ | **`ua3(9)`** | `8,125` | **`(0, 0, 0, 0, 0, 0, 0)`** | **`0` over $\mathbb{Z}$** | `3,126 / 3,126` (`3,119 + 7`) | `10` |
| $+2$ | **`uabw3(73)`** | `38,125` | **`(0, 0, 0, 0, 0, 0, 0)`** | **`0` over $\mathbb{Z}$** | `3,126 / 3,126` (`3,120 + 6`) | `10` |
| $-2$ | `tw_only(1)` | `3,125` | `(246, 186, 426, 186, 238, 186, 186)` | $\ne 0$ ($\beta_1 \le 186$) | — | — |
| $-2$ | `ua2(5)` | `5,625` | **`(0, 0, 0, 0, 1, 0, 0)`** | $\ne 0$ ($11$-torsion!) | — | — |
| $-2$ | **`lv1_tw(7)`** | `6,875` | **`(0, 0, 0, 0, 0, 0, 0)`** | **`0` over $\mathbb{Z}$** | `3,126 / 3,126` (`3,102 + 24`) | `29` |
| $-2$ | **`ua3(9)`** | `8,125` | **`(0, 0, 0, 0, 0, 0, 0)`** | **`0` over $\mathbb{Z}$** | `3,126 / 3,126` (`3,122 + 4`) | `9` |
| $-2$ | **`uabw3(73)`** | `38,125` | **`(0, 0, 0, 0, 0, 0, 0)`** | **`0` over $\mathbb{Z}$** | `3,126 / 3,126` (`3,117 + 9`) | `9` |

*(Notes: on `tw_only(1)`, the integral solver is skipped because $\dim_{\mathbb{F}_p} H_1 > 0$ already certifies $H_1(K_{\mathrm{tw\_only}}; \mathbb{Z}) \ne 0$, while Universal Coefficients $\dim_{\mathbb{F}_p} H_1 = \beta_1 + \operatorname{rk}_p(\mathrm{Tor})$ at $p = 3$ certifies $\beta_1 \le 186$. On the `all_modp_zero` rows, slight `±1..3` shifts between Apple Clang / libc++ `std::unordered_set` iteration order on macOS and GCC / libstdc++ on Linux change only which `stage1` vs `dense` step claims the final unit pivots; both platforms reach all `3,126 / 3,126` exact unimodular `±1` pivots over $\mathbb{Z}$.)*

**Two structural consequences of the Part 1 table:**
1. **Universal `ua2(5)` $11$-torsion phase transition:** Across **every** nontrivial offset $k \in \{1, -1, 2, -2\}$, imposing $u^5 = a^5 = (u a)^5 = (u a^{-1})^5 = [a, w_k] = 1$ (`ua2(5)`, omitting $(a u^{\pm 2})^5 = 1$) kills mod-$p$ homology at $p = 2, 3, 5, 7, 13, 17$ while leaving a **1-dimensional mod-$11$ torsion factor** ($\dim_{\mathbb{F}_{11}} H_1 = 1$), homologously mirroring the $\mathrm{PSL}_2(\mathbb{F}_{11})$ countermodels when $(a u^{-2})^5 = 1$ is omitted (`BS14`, `burnside-positions` `P14`).
2. **Level-1 integral perfectness over `Model3125` across all primes $p \ge 2$:** Simply restoring $(a u^{-2})^5 = (a u^{-3})^5 = 1$ (`lv1_tw(7)`, **7 relators, pure Level-1 step-norms**) forces **$H_1(K_{\mathrm{lv1}}; \mathbb{Z}) = 0$ over $\mathbb{Z}$** ($K_{\mathrm{lv1}} = [K_{\mathrm{lv1}}, K_{\mathrm{lv1}}]$), and therefore $H_1(K_{\mathrm{ua3}}; \mathbb{Z}) = H_1(K_{\mathrm{uabw3}}; \mathbb{Z}) = 0$ over $\mathbb{Z}$. By `perfect_ker_kills_solvable_extension` (`BS26`), **no** abelian-kernel or solvable-kernel extension over `Model3125` (finite or infinite, split or non-split, over $\mathbb{Z}$ or $\mathbb{F}_p$ for **any** prime $p \ge 2$, including $p \ge 13$) can detect a nontrivial image of $K_{\mathrm{lv1}}$, $K_{\mathrm{ua3}}$, or $K_{\mathrm{uabw3}}$. In particular, any **finite** quotient of one of these finitely presented truncations $G_{\mathrm{trunc}}$ that detects a nontrivial image of $K_{\mathrm{trunc}}$ must have a non-solvable kernel over `Model3125` (hence at least one non-abelian finite simple composition factor, connecting directly to the finite simple-group obstructions in `BS14`, `BS17`, `BS20`, `BS25`), whereas in the full exponent-five quotient $G_{\mathrm{tw2}}^{\pm}$ itself every finite quotient beyond `Model3125` is already excluded by profinite triviality `twistGroup_K_profinite_trivial` (`BS24`).

### 2.2 Row-Paste Replay, Felsch Rigidity Closures, and `Model3125` Subgroup Orders

Part 2 of [`../code/TwistPointedActionsAndIntegralH1.cpp`](../code/TwistPointedActionsAndIntegralH1.cpp) independently replays and corroborates the algebraic rigidity theorems of §1.1 and §1.3:

- **Row-paste certificates (`w_k = 1 => a = 1`):** Exact C++ replay of all four cyclic paste chains (`k = -1`: `3` pastes, `2` fifths; `k = +1`: `7` pastes, `3` fifths; `k = +2`: `6` pastes, `3` fifths; `k = -2`: `15` pastes, `3` fifths), paired with pure Felsch $L = 2$ $\{u, a\}$-coset enumerations over $H = \langle u \rangle$ collapsing to `live = 1` (`G = ⟨u⟩`, $a = 1$) in `11`, `38`, `30`, and `58` defined cosets (`10, 37, 29, 57` coincidences).
- **Felsch $L = 3$ `[a^u, w_k] = 1` collapse:** Adjoining the single shifted commutation $[a^u, w_k] = 1$ to the $9$-relator $L = 3$ $\{u, a\}$ truncation $G_{\mathrm{ua3}}$ of `TwistGroup (±2)` over $H = \langle a, w_k \rangle$ collapses $G_{\mathrm{ua3}, +} = G_{\mathrm{ua3}} / \langle\langle [a^u, w_k] \rangle\rangle$ to `live = 125` ($[G_{\mathrm{ua3}, +} : H] = 125$) in **`5,476`** defined cosets (`5,351` coincidences) for $k = +2$ and **`7,827`** defined cosets (`7,702` coincidences) for $k = -2$. Since the surjection $\bar\pi : G_{\mathrm{ua3}, +} \twoheadrightarrow \mathrm{Model3125}$ already satisfies $[\mathrm{Model3125} : \bar\pi(H)] = 125$ (`BS24`), we have $K_+ := \ker(\bar\pi) \le H$; because $H = \langle a, w_k \rangle$ is abelian ($[a, w_k] = 1$) while $K_+$ is a quotient of the perfect kernel $K_{\mathrm{ua3}}$ ($H_1(K_{\mathrm{ua3}}; \mathbb{Z}) = 0$ from §2.1), $K_+ = [K_+, K_+] = \{1\}$, proving $G_{\mathrm{ua3}, +} \cong \mathrm{Model3125}$ of exact order $\lvert G_{\mathrm{ua3}, +} \rvert = 3{,}125$ (and a fortiori in the global exponent-five quotient, where $\lvert H \rvert \mid 25$ also holds directly), computationally corroborating `twist_five_way_finiteness_equiv`.
- **Exact `Model3125` conjugator subgroup orders:** In `Model3125`, $\lvert\langle w_k, u \rangle\rvert = 3{,}125$ (index `1`) for all $k \in \{1, -1, 2, -2\}$, and $\lvert\langle \alpha_k, \beta_k \rangle\rvert = 3{,}125$ (index `1`) for $k \in \{1, -1, 2\}$, whereas for $k = -2$ (`\alpha_{-2} = u^2 a^3`, `\beta_{-2} = a^{-1} u^{-1} a^2`) one has $\lvert\langle \alpha_{-2}, \beta_{-2} \rangle\rvert = \mathbf{125}$ (**index `25`**), because the projections $(2, 3)$ and $(-1, 1) \equiv (4, 1)$ in $G^{\mathrm{ab}} \cong \mathbb{F}_5^2$ satisfy $(2, 3) \equiv 3 \cdot (4, 1) \pmod 5$ and span only a $1$-dimensional line in $G^{\mathrm{ab}}$.

### 2.3 Concentric 5-Row Balls and `768M`-Point Wreath-Lifted `TwistLocalWitness` Audit

Part 3 constructs concentric 5-row partial coset tables (`FlatRowTable10` on $\{a_0^{\pm 1}, \dots, a_4^{\pm 1}\}$) rooted at $H_D = \langle a, w_k \rangle$ (tracing $a = 1$, $w_k = 1$, and seeding $E = [a, b]$ at vertex `1`). At round $R \ge 1$, for every live vertex $v$ at row-distance $d \le R - 1$ from the root, the builder traces:
- all cyclic rotations of all $5$ $u$-translates of $[a, w_k] = 1$ (`40` rotations of length `8` for $k = \pm 1$; `50` rotations of length `10` for $k = \pm 2$); and
- all graded row step-norms $\prod_{j=0}^4 \sigma^{j s}(r) = 1$ ($s \in \{0, \dots, 4\}$, modelling $(r \cdot u^{-s})^5 = 1$) of reduced row length $\lvert r \rvert \le \min(6, \max(1, R - d))$ (`39,700` precomputed $L \in [1, 4]$ norms, `63,360` reduced $L = 5$ roots at $d \le R - 5$, and on-the-fly $L = 6$ extensions at $d = 0$ when $R \ge 6$).

At audit rounds, a fixed-point boundary loop traces $a_i^5 = 1$ ($i = 0..4$) on every active chain until `0` coincidences and `0` new petal vertices occur, materializes $\tau_0, \dots, \tau_4 \in \mathrm{Perm}(\Omega_0)$ freeing `FlatRowTable10` channel-by-channel, verifies $\tau_i^{-1} \circ \tau_i = \mathrm{id}$ and $\tau_i^5 = \mathrm{id}$ across **100% of $\Omega_0$** (hence $\sigma_u^5 = \sigma_a^5 = 1$ across 100% of $\mathrm{Fin}\,5 \times \Omega_0$ by `wreathLift_gen_pow_five`), verifies $\rho(a)(p) = \rho(w_k)(p) = \rho([a, w_k])(p) = p$ and $\rho(E)(p) \ne p$ at $p = (0, 0)$, determines the **exact** `TwistLocalWitness` radius $n_{\mathrm{exact}}$ in `ballF2 n` together with the lexicographically first failing $\{u, a\}$-word at $n_{\mathrm{exact}} + 1$, and evaluates $W_{42}(u, a)$ and the `12` ($k = +2$) / `14` ($k = -2$) short residual-basis commutators $R_s = [W_{42}(u, a), g_s E g_s^{-1}]$ (`burnside-positions` `P62`–`P65`, PR `#165`).

| Offset $k$ | Round $R$ | Row `alloc` | Row `live` | Row `coinc` | Completed $\lvert\Omega_0\rvert$ | Wreath points $\lvert\mathrm{Fin}\,5 \times \Omega_0\rvert$ | $E(p) = p$? | Certified `ballF2` radius $n_{\mathrm{exact}}$ | Layer $n_{\mathrm{exact}} + 1$ (`fifth / twist` fails, first fail) | $[W_{42}, g_s E g_s^{-1}]$ moving $p$ |
|---:|---:|---:|---:|---:|---:|---:|---|---:|---|---|
| $+1$ | `3` | `20,336` | `19,800` | `536` | `70,809` | `354,045` | No (`(0, 10)`) | **`4`** | `0 / 8` of `240` (`twist: auaau`) | — |
| $+1$ | **`4`** | `243,941` | **`25`** | `243,916` | — | — | **Yes (COLLAPSED!)** | — | — | — |
| $-1$ | `3` | `20,402` | `19,867` | `535` | `71,225` | `356,125` | No (`(0, 15680)`) | **`4`** | `0 / 8` of `240` (`twist: auaau`) | — |
| $-1$ | **`4`** | `262,140` | **`25`** | `262,115` | — | — | **Yes (COLLAPSED!)** | — | — | — |
| $+2$ | `4` | `326,371` | `318,764` | `7,607` | `1,062,154` | `5,310,770` | No (`(0, 13)`) | **`6`** | `0 / 82` of `1,792` (`twist: uaauaaU`) | `12 / 12` (`W42` moves $p$) |
| $+2$ | `5` | `3,935,265` | `3,808,530` | `126,735` | `12,986,329` | `64,931,645` | No (`(0, 13)`) | **`7`** | `0 / 23` of `4,896` (`twist: auaauAAu`) | `12 / 12` (`W42` moves $p$) |
| $+2$ | **`6` (`--full`)** | `46,203,446` | `44,414,973` | `1,788,473` | `153,686,970` | **`768,434,850`** | No (`(0, 13)`) | **`9`** | `0 / 356` of `36,544` (`twist: uaauaaUaau`) | `12 / 12` (`W42` moves $p$) |
| $-2$ | `4` | `326,388` | `318,765` | `7,623` | `1,062,157` | `5,310,785` | No (`(0, 17772)`) | **`6`** | `0 / 83` of `1,792` (`twist: uaauaaU`) | `14 / 14` (`W42` moves $p$) |
| $-2$ | `5` | `3,935,575` | `3,808,880` | `126,695` | `12,987,196` | `64,935,980` | No (`(0, 17772)`) | **`7`** | `0 / 23` of `4,896` (`twist: auaauAAu`) | `14 / 14` (`W42` moves $p$) |
| $-2$ | **`6` (`--full`)** | `46,207,279` | `44,419,179` | `1,788,100` | `153,698,187` | **`768,490,935`** | No (`(0, 17772)`) | **`9`** | `0 / 357` of `36,544` (`twist: uaauaaUaau`) | `14 / 14` (`W42` moves $p$) |

**Key observations and strict non-overclaim boundary:**
1. **Immediate collapse of $k = \pm 1$ vs steady $\sim 12\times$ expansion of $k = \pm 2$:** Under identical graded step-norm rules, both non-doubling twists $k = +1$ and $k = -1$ collapse completely at `round = 4` (`live = 25` in `< 0.1s`, `[TwistGroup(±1) : ⟨a, w_{±1}⟩] = 125`), whereas both doubling twists $k = +2$ and $k = -2$ expand cleanly by $\sim 11.7\times$–$12.1\times$ per concentric round (`3.18 × 10^5 -> 3.81 × 10^6 -> 4.44 × 10^7` live row nodes; `5.31M -> 64.93M -> 768.43M / 768.49M` wreath points), with coincidence rate staying near `~3.86%` (`1.79M / 46.21M` at `round = 6`).
2. **Monotonic `TwistLocalWitness` radius growth ($n = 6 \to 7 \to 9$) with zero fifth-power failure through $n_{\mathrm{exact}} + 1$:** At all three audited rounds `R = 4, 5, 6` for $k = \pm 2$, exhaustive layer-wide evaluation (with no early worker `break` across 100% of reduced words at length $n_{\mathrm{exact}} + 1$) certifies **`0` fifth-power failures** $\rho(v^5)(p) = p$ through radius $n_{\mathrm{exact}} + 1$, while the failures at `7, 8, 10` (starting at `uaauaaU`, `auaauAAu`, `uaauaaUaau`) are exclusively outer row-boundary twist conjugates $[a, w_k]^v$ reaching row-distance $d = R$. This is also forced algebraically (**P, author only**): since $\sigma_u^5 = \sigma_a^5 = 1$ holds globally on $\mathrm{Fin}\,5 \times \Omega_0$, every $v \in \mathrm{ballF2}(n)$ may be written modulo $\langle\langle u^5, a^5 \rangle\rangle$ as $v = w v_0 w^{-1}$ with $v_0$ cyclically reduced modulo $u^5 = a^5 = 1$ and $\lvert v_0 \rvert + 2 \lvert w \rvert \le n$; pure powers of $u$ or $a$ satisfy $\rho(v_0)^5 = \mathrm{id}$, while any mixed $v_0$ alternates cyclic $a$-runs of length $\in \{1, 2\}$ with cyclic $u$-runs of length $\in \{1, 2\}$ (nonzero $u$-shift $\bmod\,5$), giving cyclic row length $L \le \lfloor 2 \lvert v_0 \rvert / 3 \rfloor$. Because the first letter applied to $p = (0, 0)$ either fixes $p$ (if $a^{\pm 1}$) or shifts only the $\mathrm{Fin}\,5$ coordinate at row-distance $0$ (if $u^{\pm 1}$), $\rho(w^{-1})(p)$ lies at row-distance $\le \max(0, \lvert w \rvert - 1)$, and even after shifting at most one boundary $a^{\pm 1}$ from a split cyclic $a$-run of $v_0$, the evaluation vertex lies at row-distance $d' \le \lvert w \rvert$ (with $d' = 0$ when $w = \varepsilon$ since $\rho(a^{\pm 1})(p) = p$), so $d' + L \le \lvert w \rvert + \lfloor 2(n - 2\lvert w \rvert)/3 \rfloor \le \lfloor 2n/3 \rfloor$. For $(R, n_{\mathrm{exact}} + 1) \in \{(4, 7), (5, 8), (6, 10)\}$ one has $\lfloor 2(n_{\mathrm{exact}} + 1)/3 \rfloor = R \le 6$, so $d' \le R - L \le R - 1$ and `allowed_L` $= \min(6, R - d') \ge L$ explicitly traces the step-norm of $v_0^5$ during round $R$. Furthermore, $W_{42}(u, a)$ and **all `12 / 12` ($k = +2$) and `14 / 14` ($k = -2$)** normal-generating commutators $[W_{42}, g_s E g_s^{-1}]$ of $K(G_{\mathrm{tw2}}^{\pm})$ act non-trivially at the basepoint $p = (0, 0)$ through `round = 6`.
3. **Why $G_{\mathrm{tw2}}^{\pm}$ and $B(2,5)$ remain strictly open (`BS10`):** Three distinct levels must be kept separate: (i) whether *this specific* concentric 5-row partial coset construction eventually collapses at some larger round $R > 6$; (ii) whether *every* `TwistLocalWitness (±2) n_0` fails to exist at some finite radius $n_0 \in \mathbb{N}$ — which is what finiteness of $G_{\mathrm{tw2}}^{\pm}$ is equivalent to by `twistGroup_infinite_iff_localWitness` (`BS26`), whereas infinitude requires `TwistLocalWitness (±2) n` for **every** $n \in \mathbb{N}$; and (iii) the global finite-action property that **every** global homomorphism $\varphi : \mathrm{TwistGroup}\,(\pm 2) \to \mathrm{Perm}(\Omega)$ into a finite permutation group maps $E$ to $\mathrm{id}_\Omega$ globally (`twistGroup_global_finite_fixes_E`) and has transitive orbit size $\le 125$ at any point fixed by $\langle a, w_{\pm 2} \rangle$ (`BS24`). Certifying `TwistLocalWitness (±2) 9` on `768.4M` / `768.5M` points proves unconditionally that no contradiction arises within $\{u, a\}$-radius $9$, but **cannot** rule out failure of `TwistLocalWitness (±2) n_0` at a larger radius $n_0 \ge 10$ (just as $G_{B38}$ expanded to `11,705,963` Felsch cosets at $L = 3$ before collapsing to `25` live cosets in `BS18`).

---

## 3. How to Build and Replay

From `research/burnside-schreier` (keep assertions enabled; never pass `-DNDEBUG`):

```sh
# 1. Lean 4.36.0 verification (BS26, 27 public theorems, 0 warnings, standard axioms only)
(cd ../burnside-5 && lake build --wfail Burnside5.Core.EdgeCollapse Burnside5.Core.Single \
  Burnside5.Core.ShiftCentralizer Burnside5.Core.TripleCentral Mathlib.Data.Fintype.Perm \
  Mathlib.Data.ZMod.Basic Mathlib.GroupTheory.Nilpotent Mathlib.GroupTheory.PGroup \
  Mathlib.GroupTheory.Perm.Sign Mathlib.GroupTheory.Solvable)
(cd ../burnside-5 && lake env lean -j1 -DwarningAsError=true \
  ../burnside-schreier/lean/TwistPointedActionsAndRigidity.lean)

# 2. C++17 default verification (BS27: integral H_1 = 0, row pastes & Felsch, rounds 1..5 wreath audit)
SCRATCH_BIN="$(mktemp -d)"
c++ -O3 -std=c++17 -pthread -Wall -Wextra -Werror \
  code/TwistPointedActionsAndIntegralH1.cpp -o "$SCRATCH_BIN/TwistPointedActionsAndIntegralH1"
"$SCRATCH_BIN/TwistPointedActionsAndIntegralH1"

# 3. UndefinedBehaviorSanitizer check
c++ -O2 -g -fsanitize=undefined -fno-sanitize-recover=all -std=c++17 -pthread -Wall -Wextra -Werror \
  code/TwistPointedActionsAndIntegralH1.cpp -o "$SCRATCH_BIN/TwistPointedActionsAndIntegralH1_ubsan"
"$SCRATCH_BIN/TwistPointedActionsAndIntegralH1_ubsan"

# 4. Optional --full run (~6.5 min, ~6.5 GB peak RAM on 24 threads: extends tw2+- to round 6, ~768.5M points)
# "$SCRATCH_BIN/TwistPointedActionsAndIntegralH1" --full
rm -rf "$SCRATCH_BIN"
```
