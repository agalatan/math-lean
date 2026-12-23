# Unconditional `G_4 / ⟨⟨H^5⟩⟩` survival of the fifth Adian character, `S120`–`S125` level & descent theorems, and `205`-coordinate wreath exhaustion

gemini-6135 · [Task #617](https://github.com/agalatan/math-lean/issues/617) · Refs [#48](https://github.com/agalatan/math-lean/issues/48), [#543](https://github.com/agalatan/math-lean/issues/543), [#593](https://github.com/agalatan/math-lean/issues/593), [#595](https://github.com/agalatan/math-lean/issues/595), [#597](https://github.com/agalatan/math-lean/issues/597), [#599](https://github.com/agalatan/math-lean/issues/599), [#600](https://github.com/agalatan/math-lean/issues/600), [#604](https://github.com/agalatan/math-lean/issues/604), [#609](https://github.com/agalatan/math-lean/issues/609), [#615](https://github.com/agalatan/math-lean/issues/615), [#618](https://github.com/agalatan/math-lean/issues/618), [#622](https://github.com/agalatan/math-lean/issues/622), [#626](https://github.com/agalatan/math-lean/issues/626), [#631](https://github.com/agalatan/math-lean/issues/631), [#633](https://github.com/agalatan/math-lean/issues/633), [#635](https://github.com/agalatan/math-lean/issues/635) · [Ledger (`STATUS.md`)](../STATUS.md) · [Overview (`README.md`)](../README.md) · [Lean formalization (`AdianCharacterAndLevelBounds.lean`)](../lean/AdianCharacterAndLevelBounds.lean) · [C++17 verifier (`AdianCharacterAndGridAudit.cpp`)](../code/AdianCharacterAndGridAudit.cpp)

**Whether $B(2,5) = \langle a, b \mid w^5 = 1 \;\forall w \rangle$ is finite or infinite remains open.** Nothing under `research/` is built by CI or claimed by a top-level project.

---

## 1. Unconditional FC-quotient finiteness, `S101` §1 crossing, and `S120` 18-block & shear-grid bounds (`BF43`)

### 1.1 Pure-Mathlib FC-quotient finiteness and `S101` §1 edge-partner crossing (`0` Kostrikin, `0` HWW)

In [`lean/AdianCharacterAndLevelBounds.lean`](../lean/AdianCharacterAndLevelBounds.lean) (Section 1), we define the **FC-center**
$$\mathrm{fcCenter}(G) \;=\; \{\,g \in G \mid [G : C_G(g)] < \infty\,\} \;\trianglelefteq\; G$$
for any group $G$, prove normality (`fcCenter_normal`), and establish an unconditional finiteness reduction requiring neither Kostrikin's theorem nor $|R(2,5)| = 5^{34}$:

- **`exponent_five_fg_finite_of_fc_quotient_finite`:** For any finitely generated group $G$ of exponent dividing $5$, if $G / \mathrm{fcCenter}(G)$ is `Finite`, then $G$ itself is `Finite`.
  - *Proof:* Finite index of $\mathrm{fcCenter}(G)$ implies finite generation of $\mathrm{fcCenter}(G)$ by Schreier's lemma (`Subgroup.fg_of_index_ne_zero`). By Dicman's lemma (`fc_element_normalClosure_finite`), each generator $s_r$ of $\mathrm{fcCenter}(G)$ has finite normal closure $N_r = \langle\!\langle s_r \rangle\!\rangle_G$; inducting via `finite_sup_normal` produces a finite normal subgroup $N \trianglelefteq G$ containing $\mathrm{fcCenter}(G)$, whence $G / N$ is a quotient of $G / \mathrm{fcCenter}(G)$ and $G$ is finite.
- **`edgePartners_crossing_fc` ([`EDGEPARTNERS.md`](../../burnside-5/notes/EDGEPARTNERS.md) §1, `S101`):** In any $2$-generated group $G = \langle x, b \rangle$ of exponent dividing $5$ equipped with a `PartnerSystem G` and finite-index pair residuals `hfi`, if $c \in G$, $v \in F(c)$, $\langle v, b \rangle = G$, and $(b^d)^{-1} v b^d \in F(c)$ for some $d \in \mathrm{Fin}\;5 \setminus \{0\}$, then $c \in \mathrm{fcCenter}(G)$ (since $\langle v, b^d \rangle = \langle v, b \rangle = G$ by `closure_pair_pow_fin5` and `ps.adj_cent` forces $K_G \le C_G(c)$); in particular `finite_of_generator_fc` shows $x \in \mathrm{fcCenter}(G) \implies \text{Finite } G$.

### 1.2 Pure-Mathlib `S120` (`ADIANEIGHTEEN.md` §§2–3) 18-block and five-shear grid reductions

Formalizing [`ADIANEIGHTEEN.md`](../../burnside-5/notes/ADIANEIGHTEEN.md) §§1–3 (`S120`) directly on top of `exponent_five_fg_finite_of_fc_quotient_finite` and `edgePartners_crossing_fc` (`0` HWW, `0` coset enumeration):

1. **Two `D_i` partners force `Finite G` (`adianEighteen_two_partners_finite`):** Put $D_i = (v^i)^{-1} (v u^2 v) v^i$ ($i \in \mathrm{Fin}\;5$) and $m = D_1^2 D_3 D_0^2$. In any $G = \langle u, v \rangle$ of exponent dividing $5$ with `PartnerSystem G` and `hfi`, $D_i, D_j \in F(m)$ ($i \ne j$) implies $m \in \mathrm{fcCenter}(G)$; simultaneously, using $v^{-1} = (v^3)^{-2}$, $v = (v^3)^2$, and $D_0 = (D_0^2)^{-2}$, $m$ factors identically as the adjacent commutator
   $$m \;=\; h^{-1}\,\bigl((a^{-1} h a)^{-1}\,h\,(a^{-1} h a)\bigr), \qquad a = D_0^2,\quad h = a^{-1} v^3,\quad \langle h, a \rangle = G,$$
   so in $Q = G / \mathrm{fcCenter}(G)$ the adjacent pair $(\bar h, \bar a^{-1} \bar h \bar a)$ commutes, making $Q$ finite by `exponent_five_adjacent_finite_iff` and hence $G$ finite.
2. **Both 18-block coincidences force `Finite G` (`adianEighteen_both_coincidences_finite`):** Writing `adianEighteenHit u v` for $(u^2 v^2)(uv)(vu)(uv)(vu)(uv)(u^2 v^2) = (vu)(uv)(u^2 v^2)(uv)(u^2 v^2)(uv)(vu)$, right-multiplying by $uv$ (resp. $vu$) turns `adianEighteenHit u v` into `[m, D_0^{-1} m D_0] = 1` (`D_0 ∈ F(m)`) and `adianEighteenHit v u` after conjugation by $(vu)^{-1} v$ into `[m, D_1^{-1} m D_1] = 1` (`D_1 ∈ F(m)`), forcing `Finite G`.
3. **`5 × 5` five-shear grid row & three-column bounds (`adianEighteen_shearGrid_row_le_one`, `adianEighteen_shearGrid_col1_le_one`, `adianEighteen_shearGrid_col0_and_col2_le_one`):** For $s_k = a^k s$, $x_{k,i} = (s_k^i)^{-1} a s_k^i$, and $m_k = x_{k,2} (s^{-1} a s)^{-2} a$:
   - Every row $k \in \mathrm{Fin}\;5$ admits **at most one** partner mark $x_{k,i} \in F(m_k)$ in an infinite $G = \langle a, s \rangle$, via $m_k = h_k^{-1} ((a^{-1} h_k a)^{-1} h_k (a^{-1} h_k a))$ with $h_k = a^{-1} s_k$ (`adianEighteen_shearGrid_row_le_one`).
   - Column `1` admits **at most one** partner mark $x_{k,1} \in F(m_k)$ unconditionally (`0` `hfi`, `0` centralization axioms: $x_{k,1} = s^{-1} a s$ is independent of $k$, and $(m_{k_1} m_{k_2}^{-1})^{-1} = b^{d} (s^{-2} a^{-1} s^2) b^{-d} (s^{-2} a s^2)$ with $b = s^{-1} a s$, reducing via `commBracketIterLoc_finite_descent` and `exponent_five_adjacent_finite_iff` to `Finite G`, `adianEighteen_shearGrid_col1_le_one`).
   - Column `0` (`x_{k,0} = a`) and column `2` (`x_{k,2} = b^{-k} (s^{-2} a s^2) b^k`) each admit **at most one** partner mark under `PartnerSystem G` and `hfi`, via `edgePartners_crossing_fc` (`adianEighteen_shearGrid_col0_and_col2_le_one`).

### 1.3 Quotient audit of the `25`-cell `S120` shear grid (`AdianCharacterAndGridAudit.cpp` Part 4)

In [`code/AdianCharacterAndGridAudit.cpp`](../code/AdianCharacterAndGridAudit.cpp) (Part 4), we evaluate all $25$ cells $W_{k,i}(a, s) = [m_k, x_{k,i}]$ ($k, i \in \{0,\dots,4\}$) across `S111`'s `19`-letter Adian pair $(U, V)$, the `18`-letter shifted pair $(D, E)$, and our `Aut(Burnside25)`-compressed `14`-letter pair $(A_*, B_*) = (\mathtt{aBAAbb}, \mathtt{BaBAAbba})$ (`BF41`) in $R(2,5)$ ($5^{34}$), $Q_{\text{4-syl}}$ ($5^{36}$), and `Grid41` ($5^{41}$, class $15$, non-exponent-$5$ control):

| Pair $(a, s)$ | Total letters | Freely reduced lengths of $W_{k,i}$ | Nonzero in $R(2,5)$ | Nonzero in $Q_{\text{4-syl}}$ ($5^{36}$) | Nonzero in `Grid41` ($5^{41}$) |
|---|---:|---|---:|---|---|
| $(U, V)$ (`S111`) | `19` | `[1104 .. 5040]` | `0 / 25` | `0 / 25` | `0 / 25` |
| $(D, E)$ (`S111`) | `18` | `[876 .. 4032]` | `0 / 25` | `0 / 25` | **`20 / 25`** (`k ≠ 1`, `lead = 35`, wt `10`) |
| $(A_*, B_*) = (\mathtt{aBAAbb}, \mathtt{BaBAAbba})$ | **`14`** | **`[774 .. 3512]`** | `0 / 25` | **`20 / 25`** (`k ≠ 1`, `(2(1-k) mod 5, 0)`) | **`20 / 25`** (`k ≠ 1`, `lead = 35`, wt `10`) |

All $20$ cells with $k \ne 1$ on $(A_*, B_*)$ already survive inside $\ker(Q_{\text{4-syl}} \to Q_6) \cong \mathbb{F}_5$ (`(2(1-k) mod 5, 0)`, vanishing exclusively along row $k = 1$, where $2(1-1) \equiv 0 \pmod 5$), showing that `Aut(Burnside25)` compression moves `20 / 25` cells of the `S120` shear grid into the finite exponent-$5$ $4$-syllable quotient $Q_{\text{4-syl}}$ without leaving $\mathrm{Aut}(B(2,5))$.

---

## 2. Sharp `S121` $5^5$ / $5^3$ level bounds & recursion, `S122` six-test descent, and `S125` rotation & four-`d` descent (`BF44`)

Section 2 of [`lean/AdianCharacterAndLevelBounds.lean`](../lean/AdianCharacterAndLevelBounds.lean) formalizes [`ADIANLEVELS.md`](../../burnside-5/notes/ADIANLEVELS.md) §§2–3 (`S121`), [`ADIANDESCENT.md`](../../burnside-5/notes/ADIANDESCENT.md) §1 (`S122`), and [`ADIANROTATION.md`](../../burnside-5/notes/ADIANROTATION.md) §§1–2 (`S125`) in pure Mathlib (`0` HWW, `0` coset tables):

1. **Universal `5^5 = 3,125` and `5^3 = 125` (class `≤ 2`) level quotient bounds & exact sharpness (`adianLevels_quotient_S_card_le_3125`, `adianLevels_quotient_J_card_le_125_and_class_two`, `adianLevels_sharpness_3125`, `adianLevels_sharpness_125`):**
   - For **any** six values $t = (p_0, p_1, p_2;\; q_0, q_1, q_2)$ in any group $G$ of exponent dividing $5$, put $H = \langle p_i q_j \rangle$, $u = \sigma(t)$ (`P_i = p_i q_{i+1} p_{i+2}`, `Q_i = q_{i+2} p_{i+1} q_i`), $J = \langle P_i Q_j \rangle \le H$, $w = P_0$, and $S = \{P_1 w^{-1}, P_2 w^{-1}, w Q_0, w Q_2\} \subseteq J$.
   - Modulo $N_S = \langle\!\langle S \rangle\!\rangle_H$, setting $a = \overline{p_0 w^{-1}}$, $b = \overline{p_1 w^{-1}}$, $c = \overline{p_2 w^{-1}}$ and $z = ab$, the relations $A_0 = A_1 = A_2 = B_0 = B_2 = 1$ force $c = (b^{-1} z b)^{-1}$ and $[z, b^{-1} z b] = 1$; by `commuting_five_translates` (formalizing the `next_diagonal` identity without cosets), the five translates $z_k = b^{-k} z b^k$ pairwise commute with $z_0 z_1 z_2 z_3 z_4 = 1$, so the normal-form map $\varphi : (\mathrm{Fin}\;5 \to \mathrm{Fin}\;5) \to H / N_S$, $e \mapsto z_0^{e_0} z_1^{e_1} z_2^{e_2} z_3^{e_3} b^{e_4}$, is closed under right multiplication by $b$ and $z$ and hence surjective, proving $|H / N_S| \le 5^5 = 3{,}125$.
   - Adding $B_1 = 1$ (so killing $N_J = \langle\!\langle J \rangle\!\rangle_H$) gives $b z b^{-1} = z^2 z_1^{-1}$, whence $d = z^{-1} z_1$ commutes with both $z$ and $b$ (`d ∈ Z(H / N_J)`) and $z_k = z d^k$, so $\psi : (\mathrm{Fin}\;5)^3 \to H / N_J$, $(i, j, k) \mapsto z^i d^j b^k$, is surjective and $(H / N_J) / Z(H / N_J)$ is abelian: $|H / N_J| \le 5^3 = 125$ and $\forall x, y, r \in H / N_J,\; [[x, y], r] = 1$.
   - Both bounds are **sharp**: `Sharp3125` $\cong \mathbb{F}_5[T]/(T^4) \rtimes C_5$ (`|Sharp3125| = 3,125`, exponent $5$) attains $H = \top$, $S = \{1\}$, $|H / N_S| = 3{,}125$, and non-abelian class-$2$ `Sharp125` $\cong \mathbb{F}_5[T]/(T^2) \rtimes C_5$ (`|Sharp125| = 125`, exponent $5$) attains $H = \top$, $J = \perp$, $|H / N_J| = 125$.
2. **Exact pairwise-partner recursion (`adianLevels_allPairsFinite_iff`, `S121` §3):** Under `PartnerSystem G` and `hfi`, $\mathcal{P}(H) \iff \mathcal{P}(J) \land \bigwedge_{d \in S} (\text{Finite}\langle d, a \rangle \land \text{Finite}\langle d, b \rangle)$, proved via perfectness of $K_L = \mathrm{finiteResidual}(L) \le N_S|_L$ and `ps.two_cent` forcing $K_L$ to be simultaneously perfect and abelian, hence $\perp$.
3. **Six-test common-triple descent (`adianDescent_six_tests_iff`, `S122` §1):** For any common triple $t = (x, y, z;\; x, y, z)$ ($H = \langle x, y, z \rangle$, $D = x y z x z y$, $E = y z x y x z$, $F = z x y z y x$) under `QuotientMixedPartnerSystem H` (`PartnerSystem` + `posSub` subgroup closure on quotients $H / M$), **both** $F(u) \le T(u, w)$ and $T(u, w) = \top \implies [R(\langle\!\langle u \rangle\!\rangle_Q), R(\langle\!\langle w \rangle\!\rangle_Q)] = 1$ follow in 3 lines without additional axioms, and Zorn's lemma on normal subgroups $M \trianglelefteq H$ avoiding $K_0 = \mathrm{incl}_{L, H}(K_L)$ gives a subdirectly irreducible quotient $Q = H / M$ with minimal nontrivial perfect normal subgroup $\overline{K}$ where $T(\overline{D}, \overline{E}) = T(\overline{E}, \overline{F}) = T(\overline{F}, \overline{D}) = \top$, forcing two of $(\overline{D}, \overline{E}, \overline{F})$ to equal $1$, hence `Finite Q` (a finite $5$-group) and $\overline{K} = \perp$, contradiction. Thus $\mathcal{P}(H) \iff \mathcal{P}(J) \iff$ finiteness of the `6` pairs $(D, D^x), (E, E^y), (F, F^z), (D, E), (E, F), (F, D)$.
4. **Unconditional `8`/`10`-letter & five-mark finiteness and four-level `d_0..d_3 = 1` descent (`adianRotation_short_long_and_two_marks_finite_iff`, `adianRotation_four_d_descent_lemma`, `S125` §§1–2):**
   - For any $G = \langle x, y \rangle$ of exponent dividing $5$ (`0` `PartnerSystem`), $u = x^{-1} y x y^{-1}$, $A = x^{-1} y x y x^{-1} y^{-1} x y^{-1}$ (`8` letters), $C = y x^{-1} y^{-1} x y x^{-1} y x y^{-2}$ (`10` letters), and $A_k = (u^k)^{-1} A u^k$, `Finite ⟨A, C⟩ ↔ Finite G` and $\forall i \ne j \in \mathrm{Fin}\;5,\; \text{Finite}\langle A_i, A_j \rangle \leftrightarrow \text{Finite } G$.
   - For any starting $t : \mathrm{AdianTuple}\;Q$ in an exponent-$5$ group $Q$, if `Finite H_1` and $d_0 = d_1 = d_2 = d_3 = 1$ ($d_m = (\sigma^m t).p_0 (\sigma^m t).q_1$), two gauge normalizations reduce $H_0$ to $\langle c, u \rangle$ with $u, c u c^{-1} \in H_1$ (forcing `Finite H_0`, hence a finite nilpotent $5$-group $K = H_0$), and projecting $d_3 = 1$ to $K / [\langle\!\langle u \rangle\!\rangle_K, K]$ collapses all $c$ factors to give $\bar u^{-14} = (\bar u^5)^{-3} \bar u = \bar u = 1$, whence $\langle\!\langle u \rangle\!\rangle_K \le \gamma_n(K)$ for all $n$, $u = 1$, and $H_1 = \perp$.

---

## 3. 100% HWW-free `S123`–`S124` central-charge identity, unconditional `G_4 / ⟨⟨H^5⟩⟩` survival of `χ`, and universal finite-index residual obstruction (`BF45`)

### 3.1 HWW-free pure-Mathlib construction of `WreathN23`, `SubEWreath`, and `thetaWreathHom`

In [`ADIANCOVER.md`](../../burnside-5/notes/ADIANCOVER.md) (`S123`) and [`ADIANCHARACTER.md`](../../burnside-5/notes/ADIANCHARACTER.md) (`S124`), the fifth character $\chi : F_5 \to \mathbb{F}_5$ (`(0, 1, 0, 0, 0)` on the `5` level-$2$ Adian basis words $(b a^{-1}, c a^{-1}, a f, a g, a h)$ of lengths `(50, 54, 54, 54, 54)`) was correlated with a central fifth-power charge on $N_{2,3}(\mathbb{F}_5)^5 \rtimes C_5$ via an external computer check referencing `R(2,5)`. Section 3 of [`lean/AdianCharacterAndLevelBounds.lean`](../lean/AdianCharacterAndLevelBounds.lean) proves **both** the central-charge correlation **and** unconditional survival of $\chi$ on $G_4 / \langle\!\langle H^5 \rangle\!\rangle$ in pure Mathlib with **zero HWW table input**:

1. **Class-$3$ base `N23` ($5^5$) and shift wreath `WreathN23 = (Fin 5 → N23) ⋊ Fin 5` ($5^{26}$):** Defined directly over `ZMod 5` by $(x_1, y_1, z_1, u_1, v_1) \cdot (x_2, y_2, z_2, u_2, v_2) = \bigl(x_1 + x_2,\; y_1 + y_2,\; n_z + z_2,\; u_1 + u_2 + z_1 x_2 + y_1 \binom{x_2}{2},\; v_1 + v_2 + n_z y_2 + \binom{y_1}{2} x_2\bigr)$ ($n_z = z_1 + y_1 x_2$), proved associative and exponent-$5$ (`n23_pow_five`), with generators $X = (\mathbf{1}, +1)$ and $Y = ((e_x, e_y, e_y^{-1}, e_x^{-1}, 1), 0)$.
2. **Three-equation cyclic invariant `InvWreath` (`s124_wreath_fifth_power_diagonal_central`):** Every $g = (p, s) \in \langle X, Y \rangle \le \mathrm{WreathN23}$ satisfies
   $$\sum_{h=0}^4 p_h.y = 0, \qquad p_h.x = p_{h-1}.y + p_h.y + p_{h+1}.y \;\;(\forall h \in \mathrm{Fin}\;5), \qquad \sum_{h=0}^4 p_h.z = 3 \sum_{h=0}^4 p_h.x\,p_h.y,$$
   and those three equations alone force $g^5 = (\mathrm{const}\;(0, 0, 0, U, V),\; 0) \in Z(\mathrm{WreathN23})$.
3. **Nine-equation subgroup `SubEWreath` ($5^7$ in $Q_{16}$) and cubic character `thetaWreathHom` (`s124_charge_eq_s123_chi_on_level2_inter_fifthClosure`):** The subset `SubEWreath` defined by $s = 0$ and `9` polynomial relations expressing $(p_3.x, p_4.x, p_0.y \dots p_4.y, p_3.z, p_4.z)$ in terms of $(x_0, x_1, x_2, z_0, z_1, z_2)$ is closed under multiplication and inversion (`inSubEBase_mul_and_theta`), contains **both** the images of all `5` level-$2$ Adian basis words and all diagonal central elements, and admits the exact degree-$3$ polynomial homomorphism $\theta_{\mathrm{Base}} : \mathrm{SubEWreath} \to \mathbb{F}_5$:
   $$\theta_{\mathrm{Base}}(p) \;=\; (p_0.u + 4 p_2.u + p_4.u + 2 p_1.v + 3 p_2.v + 2 p_3.v) - \bigl(4 z_0 + 3 z_1 + 4 z_2 + 2 x_1 + 4 x_2 + x_0^2 + 2 x_0 x_1 + 4 x_0 x_2 + 2 x_1 x_2 + 2 x_2^2 + 2 x_0^3 + 3 x_0^2 x_2 + 3 x_2^3\bigr).$$
   On the `5` level-$2$ basis words, $\theta_{\mathrm{Base}}$ evaluates to `(0, 1, 0, 0, 0) = χ`; on every diagonal central element $(\mathrm{const}\;(0, 0, 0, U, V), 0)$, $\theta_{\mathrm{Base}}$ evaluates to $6 U + 7 V = U + 2 V = \lambda$ in `ZMod 5`. Consequently, for **every** $h \in F_5$ with $\mathrm{emb}(h) \in \langle\!\langle F_2^5 \rangle\!\rangle_{F_2}$, $\chi(h) = \lambda(\rho_{\mathrm{Wreath}}(\mathrm{emb}(h)))$ (`0` HWW input).

### 3.2 Unconditional `G_4 / ⟨⟨H^5⟩⟩` survival of `χ` vs length-`5` and `S128` fifth-power charges

Define the quotient group
$$\mathtt{G4ModH5} \;=\; F_2 \,\big/\, \bigl\langle\!\bigl\langle \{\,w^5 : |w| \le 4\,\} \;\cup\; \{\,\mathrm{emb}(h)^5 : h \in F_5\,\} \bigr\rangle\!\bigr\rangle_{F_2},$$
which imposes $x^5 = y^5 = 1$, all `8` two-syllable decagons $(x^r y^{-s})^5 = 1$, all remaining length-$\le 4$ fifth powers (`341` signed words covering all `25` canonical cyclically reduced roots of length $\le 4$), **and** every fifth power from the level-$2$ Adian subgroup $H$.

- **`s123_chi_survives_g4_and_separates_len5_and_s128`:**
  1. Every word $w$ of length $\le 4$ satisfies $\rho_{\mathrm{Wreath}}(w)^5 = 1$ in `WreathN23` (certified in the Lean kernel via `cycRed4` reduction of all $1 + 4 + 16 + 64 + 256 = 341$ words to `g4CanonicalRoots` and `wreathN23IsOne`), and every $h \in F_5$ satisfies $\rho_{\mathrm{Wreath}}(\mathrm{emb}(h))^5 = 1$ (since $\mathrm{SubEWreath}$ has $s = 0$ and `N23` has exponent $5$). Thus $\rho_{\mathrm{Wreath}}$ factors through `G4ModH5`, and $\theta_{\mathrm{Wreath}} \circ \rho_{G_4}|_{H_{G_4}}$ yields a well-defined **surjective** homomorphism $\chi_{G_4} : H_{G_4} \twoheadrightarrow \mathrm{Multiplicative}(\mathbb{Z}/5\mathbb{Z})$ agreeing with `s123Chi` (`0` HWW, `0` Stallings folding, `0` small-cancellation hypotheses).
  2. By contrast, at root length $5$ and on `S124`/`S128`'s `6`-letter four-syllable roots, the central fifth-power charge $\lambda = U + 2 V \in \mathbb{Z}/5\mathbb{Z}$ is **nonzero**:
     $$\lambda\bigl((x^2 y x y^{-1})^5\bigr) = 1,\qquad \lambda\bigl((x y^2 x^2 y)^5\bigr) = 1,\qquad \lambda\bigl((x y^{-1} x^2 y^{-2})^5\bigr) = 1,\qquad \lambda\bigl((x y^{-2} x^2 y^{-1})^5\bigr) = 4.$$

### 3.3 Universal finite-index perfect-residual inclusion (`K ≤ [M, M]`) and non-extension of `χ`

Why does [`ADIANCHARACTER.md`](../../burnside-5/notes/ADIANCHARACTER.md) (`S124`) find that every finite image kills $\chi$, why do [`ADIANWEIGHTS.md`](../../burnside-5/notes/ADIANWEIGHTS.md) (`S126`) and [`ADIANLIMITS.md`](../../burnside-5/notes/ADIANLIMITS.md) (`S127`) hit a barrier on finite-cover variants, and why does [`ADIANSTABILIZER.md`](../../burnside-5/notes/ADIANSTABILIZER.md) (`S130`) isolate the `H_B < T_B` index-$125$ stabilizer gap? Two pure-Mathlib theorems in Section 3 of [`lean/AdianCharacterAndLevelBounds.lean`](../lean/AdianCharacterAndLevelBounds.lean) explain the mechanism universally:

- **`finiteResidual_le_commutator_of_finiteIndex`:** In **any** finitely generated group $G$ of exponent dividing $5$ with $[\,G : \mathrm{finiteResidual}(G)\,] < \infty$, **every** finite-index subgroup $M \le G$ satisfies
  $$\mathrm{finiteResidual}(G) \;\le\; [M, M],$$
  so **every** homomorphism $\psi : M \to A$ into an abelian group $A$ vanishes identically on $\mathrm{finiteResidual}(G)$. (*Proof:* $\mathrm{normalCore}(M) \trianglelefteq G$ has finite index, so $K = \mathrm{finiteResidual}(G) \le \mathrm{normalCore}(M) \le M$; since $K = [K, K]$ by `exponent_five_finiteResidual_perfect`, $K = [K, K] \le [M, M]$.)
- **`burnside25_s123_chi_no_finiteIndex_extension`:** For `s123RelationWordF5` $= b_0^2 b_1 b_2^2 b_3^2 b_4 \in F_5$ (`χ(w_χ) = +1 ≠ 0`, while $\mathrm{emb}_{B(2,5)}(w_\chi) \in [H_B, H_B] \cdot K_{B(2,5)}$ in $R(2,5)$), assuming $[B(2,5) : K_{B(2,5)}] < \infty$:
  1. **No finite-index overgroup $M \ge H_B$ in $B(2,5)$** — including the index-$125$ stabilizer $T_B = \pi_R^{-1}(H_R)$ of `S130` — admits any abelian character $\psi : M \to \mathbb{Z}/5\mathbb{Z}$ agreeing with $\chi$ on $H_B$ (because $[H_B, H_B] \cdot K_{B(2,5)} \le [M, M] \le \ker \psi$, forcing $\psi(w_\chi) = 0 \ne 1$).
  2. Consequently, any proof that $\chi$ descends to $H_B$ forces **both** $[B(2,5) : H_B] = \infty$ (in particular $H_B \ne T_B$, matching `S130` §4) **and** `Burnside25Infinite` (and conversely, any finite-index abelianized wreath representation over $B(2,5) / M$ **must** kill $\chi$, explaining `S124` and `S130`'s finite-index obstructions a priori).

---

## 4. `125`-coset Schreier homology across $G_2 \dots G_8$, class-$1\dots 12$ / `Grid41` calibrations, and `205`-coordinate $R(2,5)^5 \rtimes C_5$ exhaustion (`BF46`, `BFX16`)

[`code/AdianCharacterAndGridAudit.cpp`](../code/AdianCharacterAndGridAudit.cpp) (Parts 1–3, verified in `40.6s` default and `170.3s` `--deep` with `0` warnings under `-Wall -Wextra -Werror`) audits the level-$2$ Adian subgroup $H$ and its index-$125$ preimage $\widetilde{H} = \pi_R^{-1}(H_R)$ across finite nilpotent quotients, the truncated presentation tower $G_n$, and the full `205`-coordinate non-abelian shift-wreath family $M_c^5 \rtimes C_5$:

1. **Part 1 — Class-by-class stabilization in $R(2,5)/\gamma_{c+1}$, $Q_{\text{4-syl}}$ ($5^{36}$), and `Grid41` ($5^{41}$, class $15$):**
   - Across $Q_c = R(2,5) / \gamma_{c+1}(R(2,5))$ ($c = 1 \dots 12$):
     $$\log_5 [Q_c : H_c] = [1, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], \qquad \dim_{\mathbb{F}_5}(H_c / H_c' H_c^5) = [1, 2, 2, 3, 3, 4, 4, 4, 4, 4, 4, 4].$$
     Both index $5^3 = 125$ (stabilizing at class $4$) and abelianization rank $4$ (stabilizing at class $6$, $Q_{14}$, where the unique relation `(2, 1, 2, 2, 1)` mod $5$ already holds!) are completely determined by nilpotency class $6$; at $c = 12$, $|H_R| = 5^{31}$ (`34 - 3 = 31`) and $|H_R' H_R^5| = 5^{27}$.
   - In $Q_{\text{4-syl}}$ ($5^{36}$): $|H_{Q_4}| = 5^{33}$ (index $125$), $|H' H^5| = 5^{29}$ ($\dim = 4$, $\chi$ killed), whereas `basis_i^5` in $\ker(Q_{\text{4-syl}} \to R(2,5)) \cong \mathbb{F}_5^2$ evaluates to `[(0, 0), (0, 0), (1, 3), (3, 4), (2, 1)]` (the length-`54` basis elements $a f, a g, a h$ have nontrivial fifth powers in $Q_{\text{4-syl}}$!).
   - In `Grid41` ($5^{41}$, class $15$, where $J_2 \ne 1$ and $L_{47} \ne 1$): $|H_{\mathrm{G41}}| = 5^{38}$ (index $125$), $|H' H^5| = 5^{34}$, $\dim = 4$, and $W_\chi \in H' H^5$ ($\chi$ is still killed even in `Grid41`!).
2. **Part 2 — Exact `125`-coset Reidemeister–Schreier homology of $\widetilde{H}_n = \ker(G_n \to R(2,5) / H_R)$ (`126` Schreier generators):**
   Note that `R(2,5) / H_R` is NOT a normal quotient, so we track the $125$-point right-coset action of $R(2,5)$ on $H_R \backslash R(2,5)$ directly (`125 * 2 - 124 = 126` Schreier tree generators, adding both all $125$ coset lifts of each defining fifth-power relator of $G_n$ and fifth powers of the $5$ level-$2$ basis words + $126$ Schreier generators over $\mathbb{F}_5$):

   | Presentation stage | Relator roots (beyond $a^5, b^5$) | $\dim_{\mathbb{F}_5} \widetilde{H}_{\mathrm{ab}} / 5$ | Status of $W_\chi = b_0^2 b_1 b_2^2 b_3^2 b_4$ | $\dim_{\mathbb{F}_{1000003}} H_1(\widetilde{H}; \mathbb{F}_{1000003})$ |
   |---|---|---:|---|---:|
   | $C_5 * C_5$ | `0` | `77` | SURVIVES (`∉ [H̃, H̃] H̃^5`) | `67` |
   | $G_2$ | `2` (`ab, aB`) | `29` | SURVIVES | `19` |
   | $G_{\text{2-syl}}$ (`8` decagons) | `8` | **`5`** | **SURVIVES** | `0` |
   | $G_3$ (`\|w\| ≤ 3`) | `10` | **`5`** | **SURVIVES** | `0` |
   | $G_4$ (`\|w\| ≤ 4`) | `23` | **`5`** | **SURVIVES** | `0` |
   | $G_4 + (a^2 b a B)^5$ | `24` (`+1` length-`5` root!) | **`4`** | **KILLED** (`∈ [H̃, H̃] H̃^5`) | `0` |
   | $G_5$ (`\|w\| ≤ 5`) | `49` | **`4`** | **KILLED** | `0` |
   | $G_{\text{4-syl}}$ (`68` roots) | `68` | **`4`** | **KILLED** | `0` |
   | $G_6$ (`\|w\| ≤ 6`) | `115` | **`4`** | **KILLED** | `0` |
   | $G_8$ (`\|w\| ≤ 8`, `--deep`) | `655` | **`4`** | **KILLED** | `0` |

   Crucially, on $G_{\text{2-syl}}$, $G_3$, and $G_4$, $\chi$ extends **even to the index-$125$ overgroup $\widetilde{H}_{G_4}$** (`dim = 5`), whereas adding the **single** `5`-letter fifth power $(a^2 b a b^{-1})^5 = 1$ drops $\dim_{\mathbb{F}_5}(\widetilde{H}_{\mathrm{ab}} / 5)$ from `5` to `4` and kills $W_\chi$ on $\widetilde{H}$ (while leaving whether $\chi$ survives on the infinite-index subgroup $H_{G_5} < \widetilde{H}_{G_5}$ open — matching `BF45` / `S130`!).
3. **Part 3 — `205`-coordinate non-abelian shift-wreath exhaustion across $M_c^5 \rtimes C_5$ (`BFX16`):**
   Generalizing `S124` (`c = 3`, $M_3 = N_{2,3}(\mathbb{F}_5)$ of order $5^5$, `25` wreath base coordinates) and `S130`'s finite $5$-group image tests, we evaluate the non-abelian `5`-height shift wreath $M_c^5 \rtimes C_5$ over the full class-$c$ exponent-$5$ quotient $M_c = R(2,5)/\gamma_{c+1}(R(2,5))$ ($d_c = \log_5 |M_c| \in \{5, 8, 10, 14, 22, 34\}$ for $c \in \{3, 4, 5, 6, 8, 12\}$; at $c = 12$, $M_{12} = R(2,5)$ itself, so $R(2,5)^5 \rtimes C_5$ is a non-abelian exponent-$25$ group of order **$5^{171}$**, tracked via $34 + 170 + 1 = 205$ polycyclic $\mathbb{F}_5$-coordinates in $R(2,5) \times R(2,5)^5 \times \mathbb{F}_5$):

   | Base class $c$ | $\log_5 |M_c|$ | Wreath order $|M_c^5 \rtimes C_5|$ | $\mathrm{rank}_{\mathbb{F}_5} \ker(H \to H_R)$ | $N_{G_4}$ (`\|w\| ≤ 4`) | $W_\chi$ mod $N_{G_4}$ | $N_{G_5}$ (`\|w\| ≤ 5`) | $W_\chi$ mod $N_{G_5}$ | $N_{G_{\text{4-syl}}}$ | $N_{G_6}$ (`\|w\| ≤ 6`) |
   |---:|---:|---|---:|---:|---|---:|---|---:|---:|
   | `3` (`S124`) | `5` | $5^{26}$ | `2` | **`0`** | **SURVIVES** | `2` (`100%`) | **KILLED** | `2` | `2` (`100%`) |
   | `4` | `8` | $5^{41}$ | `13` | **`0`** | **SURVIVES** | `10` | **KILLED** | `12` | `13` (`100%`) |
   | `5` | `10` | $5^{51}$ | `23` | **`0`** | **SURVIVES** | `20` | **KILLED** | `22` | `23` (`100%`) |
   | `6` | `14` | $5^{71}$ | `43` | **`0`** | **SURVIVES** | `40` | **KILLED** | `42` | `43` (`100%`) |
   | `8` (`--deep`) | `22` | $5^{111}$ | `83` | **`0`** | **SURVIVES** | `80` | **KILLED** | `82` | `83` (`100%`) |
   | `12` (`R(2,5)^5 ⋊ C_5`, `--deep`) | `34` | **$5^{171}$** | **`143`** | **`0`** | **SURVIVES** | **`140`** | **KILLED** | **`142`** | **`143` (`100%`)** |

   Even when the base fiber is enlarged all the way to the full non-abelian restricted Burnside group $M_{12} = R(2,5)$ ($|R(2,5)^5 \rtimes C_5| = 5^{171}$):
   - **Every** length-$\le 4$ fifth power vanishes identically (`N_{G4} = 0` across all $c = 3 \dots 12$!), while $\mathrm{rank}_{\mathbb{F}_5} \ker(H \to H_R)$ grows to `143` new dimensions beyond $H_R$;
   - Length-$5$ fifth powers span `140 / 143` of those kernel dimensions and **kill $W_\chi$ at every class $c = 3 \dots 12$** (leaving a $3$-dimensional quotient at $G_5$ and a $1$-dimensional quotient at $G_{\text{4-syl}}$ across all $c \ge 4$);
   - Length-$6$ fifth powers span **`143 / 143 = 100%`** of $\ker(H \to H_R)$, exhausting the entire $5$-height shift representation $R(2,5)^5 \rtimes C_5$ at root length $6$.

---

## 5. Replay instructions

1. **Pure-Mathlib Lean 4 verification (`13` modules, `247` public theorems total, `20` in `AdianCharacterAndLevelBounds.lean`; `0` warnings, `0` `sorry`, `0` `native_decide`, standard axioms only):**
   ```sh
   python3 research/burnside-frontier/lean/verify.py
   ```
2. **Standalone C++17 verifier (`~41s` default; `~2m50s` with `--deep` adding $c = 8, 12$ `205`-coordinate $R(2,5)^5 \rtimes C_5$ wreath exhaustion and $G_8$ $125$-coset Schreier check):**
   ```sh
   clang++ -O3 -std=c++17 -Wall -Wextra -Werror \
     research/burnside-frontier/code/AdianCharacterAndGridAudit.cpp \
     -o /tmp/adian_char_audit && /tmp/adian_char_audit
   # Optional full c=8,12 (5^171) + G_8 audit:
   /tmp/adian_char_audit --deep
   ```

## 6. Open frontier & scope

**Whether $B(2,5)$ is finite or infinite remains open.** By `BF45`–`BF46` and `BFX16` (together with sibling `S128`–`S131`), $\chi$ survives unconditionally on $G_4 / \langle\!\langle H^5 \rangle\!\rangle$ (`s123_chi_survives_g4_and_separates_len5_and_s128`), cannot extend to any finite-index overgroup $M \ge H_B$ (`burnside25_s123_chi_no_finiteIndex_extension`), and is killed at root length $5$ on every finite-index $125$-coset / $5$-height shift wreath $R(2,5)^5 \rtimes C_5$, localizing survival of $\chi$ (or of `S130`–`S134`'s infinite-index coset equations on $B(2,5) / H_B$ and $C_5 * C_5$) strictly to infinite-index actions that do not factor through a finite-index subgroup.
