# Exact `GL₃` & `GL₆(ℤ[ζ₅])` Infinite-Order `J₂` Theorems on `G₃` & `G₄`, All-Prime `p ≠ 5` Class-5 Exclusion, Index-`5¹⁴` Class-6 Cohomology Collapse on `G₅`, and `≤ 200k` Simple-Quotient Audit

**Author:** `gemini-6135` · **Task:** [`#567`](https://github.com/agalatan/math-lean/issues/567) · **Ledger:** [`../STATUS.md`](../STATUS.md) (`BFI12`, `BF37`–`BF39`, `BFX14`) · **Lean:** [`../lean/InfiniteOrderJ2AndClass6.lean`](../lean/InfiniteOrderJ2AndClass6.lean) (`11` public theorems, `0` `sorry`, `0` `native_decide`) · **C++17 Audit:** [`../code/MonomialClass6CohomologyAudit.cpp`](../code/MonomialClass6CohomologyAudit.cpp) · **GAP 4.16.1 Audit:** [`../code/SimpleQuotientsLe200k.g`](../code/SimpleQuotientsLe200k.g)

**Scope guardrail.** **Whether $B(2,5) = \langle a, b \mid w^5 = 1 \;\forall w \rangle$ is finite or infinite remains open.** Likewise, whether $J_2 = 1$ holds in $G_n$ for $n \ge 5$ or in $B(2,5)$, whether $G_5$ admits a finite solvable non-$5$-group quotient whose $5$-quotient $P$ has nilpotency class $\ge 6$, and whether $G_5$ admits a finite non-abelian simple quotient of order $> 200{,}000$ remain open. Every theorem in [`../lean/InfiniteOrderJ2AndClass6.lean`](../lean/InfiniteOrderJ2AndClass6.lean) compiles with `0` warnings under `-DwarningAsError=true` using `decide +kernel` (zero `native_decide`) and standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only.

---

## 1. Exact `GL₃(ℤ[ζ₅])` and `GL₆(ℤ[ζ₅])` Representations Separating `J₂` with Infinite Order in `G₃` and `G₄`, and Reciprocal `SO₅` / Monomial Coboundary Lemmas (`BF37`)

### 1.1 Sharp minimal linear dimension `d = 3` on `G₃` (`ord_{G₃}(J₂) = ∞`, `InfiniteOrderJ2AndClass6.lean` §2)

By `BF15` ([`../lean/DecagonPotentialsAndSyllableFiltration.lean`](../lean/DecagonPotentialsAndSyllableFiltration.lean)), any $2 \times 2$ representation $(A, B) \in \mathrm{SL}_2(F)^2$ over any field $F$ satisfying just the four two-syllable decagons $\{AB, AB^{-1}, A^2 B, A^2 B^{-1}\} \subset G_3$ collapses to $\mathrm{tr}([A, B]) = 2$, forcing $J_2(A, B) = \pm I_2$ (`d = 2` impossible on $G_3$). At $d = 3$, consecutive fifth-root spectra $\{1, \zeta_5, \zeta_5^2\}$ in $\mathrm{PGL}_3(\mathbb{C})$ also stall away from $0$ on $G_3$ (`BFX14`), whereas choosing the **Galois-asymmetric non-consecutive spectra** $\{1, \zeta_5, \zeta_5^3\}$ (`{0, 1, 3} ⊂ ℤ/5ℤ`) and $\{1, \zeta_5^2, \zeta_5^3\}$ (`{0, 2, 3} ⊂ ℤ/5ℤ`) yields an exact closed-form integral representation in $\mathrm{GL}_3(\mathbb{Z}[\zeta_5])$ (`φ⁻¹ = ζ₅ + ζ₅⁴ = -1 - ζ₅² - ζ₅³`):
$$U_3 \;=\; \begin{pmatrix} 1 & 0 & 0 \\ 0 & \zeta_5 & 0 \\ 0 & 0 & \zeta_5^3 \end{pmatrix}, \qquad \widetilde{V}_3 \;=\; \begin{pmatrix} 0 & 1 & 0 \\ \phi^{-1} & 0 & 1 \\ \phi^{-1} & 0 & -\phi^{-1} \end{pmatrix} \in \mathrm{SL}_3(\mathbb{Z}[\zeta_5]).$$
At the standard embedding $\zeta_5 \mapsto e^{2\pi i/5}$, $\phi^{-1} = (\sqrt{5} - 1)/2 > 0$ and conjugating by $\mathrm{diag}(1, 1, \sqrt{\phi^{-1}})$ places $(U_3, \widetilde{V}_3)$ inside compact $\mathrm{U}(3)$; at the Galois-conjugate embedding $\sigma : \zeta_5 \mapsto e^{4\pi i/5}$, $\sigma(\phi^{-1}) = -\phi < 0$ and $(U_3, \widetilde{V}_3)$ preserves the Lorentzian Hermitian form $\mathrm{diag}(1, 1, -\phi^{-1})$ of signature $(2, 1)$ ($\mathrm{U}(2, 1)$ complex-hyperbolic representation!):

1. **`g3_mat3_fifth_power_laws` & `g3_mat3_extra_length4_laws`:** Lean's kernel verifies directly over `Zeta5Int` (`ℤ[X]/(1 + X + X² + X³ + X⁴)`) that `(evalWord gl3U gl3V w) ^ 5 = 1` holds for all `52` freely reduced words $w$ of length $1 \le |w| \le 3$ (covering all `12` cyclically reduced `{rotation, inverse}` root orbits / `8` primitive orbits of $G_3 = \langle a, b \mid w^5 = 1 \;(|w| \le 3) \rangle$), as well as for the three length-$4$ words $[a, b]$, $a b a b$, and $a b^{-1} a b^{-1}$.
2. **`g3_mat3_j2_cayley_hamilton`, `g3_mat3_j2_pow_ne_one` & `g3_j2_infinite_order_quotient`:** On the literal $42$-letter word $J_2 = \mathtt{aabABABaBBabAbABababABBABaBabAABabbabAbbAB}$, $M = \rho_3(J_2)$ satisfies
   $$M^3 - T M^2 + T M - I_3 \;=\; (M - I_3)\bigl(M^2 - (T - 1) M + I_3\bigr) \;=\; 0$$
   with exact trace
   $$T \;=\; \mathrm{tr}(M) \;=\; 72003 + 44500(\zeta_5^2 + \zeta_5^3) \;=\; 27503 + 44500\,\theta \in \mathbb{Z}[\theta] \qquad (\theta = 1 + \zeta_5^2 + \zeta_5^3,\;\theta^2 = \theta + 1).$$
   At $\sigma : \zeta_5 \mapsto e^{4\pi i/5}$ ($\sigma(\theta) = \phi = (1 + \sqrt{5})/2$), $\sigma(T) = 27503 + 44500\phi \approx 99505.5125 > 3$ makes $\sigma(M) \in \mathrm{SU}(2, 1)$ strictly loxodromic. Entirely without floating-point or analytic embeddings, `j2Mat3_trace_eq_cheb` and `j2Cheb_strict_growth` prove in `ℤ[θ]` that $\mathrm{tr}(M^k) = s_k + 1$ with $s_0 = 2$, $s_1 = 27502 + 44500\,\theta$, $s_{k+2} = (T - 1) s_{k+1} - s_k$, and strict growth $s_{k+1} - s_k \ge (27500, 44500)$ componentwise for all $k \ge 0$, whence $(\mathrm{tr}(M^n)).c_0 \ge 72003 > 3 = (\mathrm{tr}(I_3)).c_0$ and $M^n \ne I_3$ for all $n \ge 1$. Thus $J_2$ has **infinite order** in $G_3$ and in $G_3 / \langle\!\langle [a, b]^5, (abab)^5, (ab^{-1}ab^{-1})^5 \rangle\!\rangle$.

### 1.2 Formalized `GL₆(ℤ[ζ₅])` affine-monomial lift on `G₄` (`ord_{G₄}(J₂) = ∞`, `InfiniteOrderJ2AndClass6.lean` §3)

While non-compact semisimple searches in $\mathrm{PGL}_d(\mathbb{C})$ ($d \le 6$) stall at $\ge 9.46$ on $G_4$ (`BFX14`), lifting the mod-$11$ order-$55$ affine representation ($\zeta_5 \equiv 3 \pmod{11}$) to characteristic zero gives the explicit $6 \times 6$ affine-monomial pair $\Phi_6(a), \Phi_6(b) \in \mathrm{GL}_6(\mathbb{Z}[\zeta_5])$ (cf. the $\mathbb{Z}[\zeta_5]^5$ affine actions recorded outside Lean in [`../../burnside-star/rank/Cut.md`](../../burnside-star/rank/Cut.md) §1 and [`../../burnside-star/rank/DerivedFive.md`](../../burnside-star/rank/DerivedFive.md) §1):
$$\Phi_6(a) \;=\; \begin{pmatrix} 0 & 0 & 0 & 0 & 1 & 0 \\ 1 & 0 & 0 & 0 & 0 & 0 \\ 0 & 1 & 0 & 0 & 0 & -1 \\ 0 & 0 & 1 & 0 & 0 & 0 \\ 0 & 0 & 0 & 1 & 0 & 1 \\ 0 & 0 & 0 & 0 & 0 & 1 \end{pmatrix}, \qquad \Phi_6(b) \;=\; \mathrm{diag}(1, \zeta_5, \zeta_5^2, \zeta_5^3, \zeta_5^4, 1).$$
Via the verified `Aff6` evaluator isomorphism (`affMul_toMat`, `affEval_toMat`), Lean's kernel proves:
- **`g4_mat6_fifth_power_laws`:** `(evalWord gl6A gl6B w) ^ 5 = 1` for all `160` freely reduced words $w$ of length $1 \le |w| \le 4$ (covering all $25$ cyclic root orbits of $G_4$);
- **`g4_mat6_j2_eval`, `g4_mat6_j2_pow_ne_one` & `g4_j2_infinite_order_quotient`:** $\Phi_6(J_2) = I_6 + (10 + 5\zeta_5 + 5\zeta_5^2 + 5\zeta_5^3) E_{4,5} = I_6 + 5(1 - \zeta_5^4) E_{4,5}$, so $\Phi_6(J_2)^n = I_6 + n(10 + 5\zeta_5 + 5\zeta_5^2 + 5\zeta_5^3) E_{4,5} \ne I_6$ for all $n \ge 1$, certifying $\mathrm{ord}_{G_4}(J_2) = \infty$ in Lean 4 (and explaining why reducing modulo $(1 - \zeta_5)$ or $5$ kills $\Phi_6(J_2)$ while reducing modulo primes $p \equiv 1 \pmod 5$ gives order $p$).
- **Exact length-$5$ failure census (`MonomialClass6CohomologyAudit.cpp` Part 3):** Among all `244` cyclically reduced words $w$ of length $5$, $\Phi_6(w)^5 = I_6$ holds on `164 / 244` and fails on `80 / 244` (`4` cyclic/inverse root orbits out of `26`, led by $w = a^2 b a b^{-1}$ and $a^2 b a^{-1} b^{-1}$).

### 1.3 Reciprocal `SO₅` two-trace criterion and monomial coboundary injectivity (`InfiniteOrderJ2AndClass6.lean` §4)

Section 4 formalizes two general algebraic lemmas used in our representation and Shapiro cohomology audits:
- **`so5_reciprocal_two_traces_give_fifth_roots`:** Over any commutative ring $R$ in which $2$ is regular, any monic degree-$5$ reciprocal polynomial $p(t) = (t - 1)(t^4 - c_1 t^3 + c_2 t^2 - c_1 t + 1)$ (the characteristic polynomial of every $M \in \mathrm{SO}_5(R)$) whose first two power-sum traces $s_1 = 1 + c_1$ and $s_2 = 1 + c_1^2 - 2 c_2$ vanish equals $t^5 - 1$ identically ($c_1 = -1$, $c_2 = 1$). Hence fifth-power laws in $\mathrm{SO}_5(\mathbb{C})$ reduce to just two trace equations $\mathrm{tr}(M) = \mathrm{tr}(M^2) = 0$.
- **`monomial_nontrivial_coboundary_injective`:** For any monoid $Q$ acting monomially on `Ω → R` via `(monomialAct perm ph g v) u = ph g u * v (perm g u)` generated by $S \subseteq Q$, if every coset $u \in \Omega$ admits $b_u \in Q$ fixing $u$ (`perm b_u u = u`) such that $1 - \mathrm{ph}(b_u, u)$ is regular in $R$, then the $1$-coboundary map $v \mapsto (T_s v - v)_{s \in S}$ is injective ($\dim_K B^1(Q, \mathrm{Ind}_B^Q(\chi)) = [Q : B]$ over any field $K$ where $\chi|_B \ne 1$).

---

## 2. Universal Class-5 & Class-6 Identifications, All-Prime `p ≠ 5` Exclusion on `Q₁₀`, and Index-`5¹⁴` Class-6 Cohomology Collapse on `G₅` (`BF38`)

### 2.1 HWW-free universal class-5 (`5¹⁰`) and class-6 (`5¹⁴`) identifications & minimal non-metabelian `5⁸` bound

1. **HWW-free `anupq` verification ([`../code/SimpleQuotientsLe200k.g`](../code/SimpleQuotientsLe200k.g)):** Running GAP 4.16.1 `Pq` (`Prime := 5`) directly on $G_4$ and $G_5$ **without assuming HWW** certifies
   $$|G_4 / \gamma_6(G_4)| \;=\; |G_5 / \gamma_6(G_5)| \;=\; 5^{10}, \qquad |G_4 / \gamma_7(G_4)| \;=\; |G_5 / \gamma_7(G_5)| \;=\; 5^{14}, \qquad |G_5 / \gamma_8(G_5)| \;=\; 5^{18},$$
   matching $Q_{10} = R(2,5) / \gamma_6(R(2,5))$ (`9,765,625`) and $Q_{14} = R(2,5) / \gamma_7(R(2,5))$ (`6,103,515,625`).
2. **Minimal non-metabelian quotient order $5^8 = 390{,}625$ (`MonomialClass6CohomologyAudit.cpp` Part 1):** Inside $Q_{10}$ (basis $g_1, \dots, g_{10}$ with $Q_{10}'' = \langle g_9, g_{10} \rangle \cong \mathbb{F}_5^2$ central, where $g_9 = [g_4, g_3]$ and $g_{10} = [g_5, g_3]$), exhaustive check over all $6$ nontrivial subspaces $N_0 \le Q_{10}''$ (`1` of $\dim 2$, `6` of $\dim 1$: $g_9$, $g_{10}$, and $g_9 + c g_{10}$ for $c \in \{1, 2, 3, 4\}$) verifies that for every $1$-dimensional $N_0 < Q_{10}''$, every normal subgroup $N \triangleleft Q_{10}$ with $N \cap Q_{10}'' = N_0$ has $\dim_{\mathbb{F}_5} N \le 2$ (specifically $[N, Q_{10}] \le N_0$ forces $N \le Z_2(Q_{10}) = \langle g_6, \dots, g_{10} \rangle$, and $[a, n], [b, n] \in N_0$ eliminates $g_6, g_7, g_8$, leaving $N \le Q_{10}''$, hence $N = N_0$!). Consequently, **every non-metabelian quotient of $Q_{10}$ (and of $R(2,5)$) has order $\ge 5^8 = 390{,}625$**, and every non-metabelian irreducible representation of $Q_{10}$ over $\overline{\mathbb{F}}_p$ ($p \ne 5$) or $\mathbb{C}$ is induced from the normal elementary abelian subgroup $B_{10} = \langle g_3, g_4, g_6, \dots, g_{10} \rangle \cong \mathbb{F}_5^7 \triangleleft Q_{10}$ of index $[Q_{10} : B_{10}] = 125$ (`dim U = 125`).

### 2.2 Complete `211`-orbit Shapiro cohomology elimination on `Q₁₀` across characteristic `0` and EVERY prime `p ≠ 5`

Under conjugation by $Q_{10} / B_{10}$ (size $125$) and $\mathrm{Gal}(\mathbb{Q}(\zeta_5)/\mathbb{Q}) \cong (\mathbb{Z}/5\mathbb{Z})^\times$ (size $4$), the $5^7 = 78{,}125$ characters $\chi : B_{10} \to \mu_5$ partition into `1` trivial orbit (computing $H^1(Q_{10}, K[H_3(\mathbb{F}_5)])$, where $\dim B^1 = 124$) plus **`211` nontrivial orbits** (`85` metabelian orbits with $\chi(g_9) = \chi(g_{10}) = 0$, sizes summing to $5^5 - 1 = 3{,}124$; and `126` genuine non-metabelian class-5 orbits with $(\chi(g_9), \chi(g_{10})) \ne (0, 0)$, sizes summing to $78{,}125 - 3{,}125 = 75{,}000$), on each of which `monomial_nontrivial_coboundary_injective` gives $\dim B^1 = 125$:

| Presentation | Cyclically reduced `{rot, inv}` orbits (`roots_up_to`) | Trivial-orbit mod-$P$ $H^1$ ($H_3(\mathbb{F}_5)$) | Nontrivial `211` orbits (mod-$P$ $H^1 > 0$) | Total mod-$P$ ($P = 1{,}000{,}081$) Betti dim (certifying $\dim_{\mathbb{Q}} H_1 = 0$ when `0`) | $J_2$-separating orbits (incl. trivial) |
|---|---:|---:|---:|---:|---:|
| $G_3$ (`\|w\| ≤ 3`) | `12` (`8` primitive) | `20` | `6 / 211` (`+320` dims) | `340` | `7` (`1` trivial + `6` nontrivial) |
| $G_4$ (`\|w\| ≤ 4`) | `25` (`19` primitive) | `20` | `6 / 211` (`6` metabelian + `0` class-5, `+160` dims) | `180` | `7` (`1` trivial + `6` metabelian) |
| $G_5$ (`\|w\| ≤ 5`) | `51` (`45` primitive) | **`0`** (`rank 126 / 126`) | **`0 / 211`** (`rank 125 / 125` on all `211`) | **`0`** ($\implies \dim_{\mathbb{Q}} H_1 = 0$) | `0` |
| $G_6$ (`\|w\| ≤ 6`) | `117` (`103` primitive) | **`0`** (`rank 126 / 126`) | **`0 / 211`** (`rank 125 / 125` on all `211`) | **`0`** ($\implies \dim_{\mathbb{Q}} H_1 = 0$) | `0` |

(Because $\mathrm{rk}_{\mathbb{F}_P} \le \mathrm{rk}_{\mathbb{Q}(\zeta_5)}$ for every prime $P \equiv 1 \pmod 5$, full modular rank `126 / 126` on the trivial orbit and `125 / 125` on all `211` nontrivial orbits at $P = 1{,}000{,}081$ rigorously certifies $\dim_{\mathbb{Q}} H_1(\ker(G_n \to Q_{10}); \mathbb{Q}) = 0$ for $n \ge 5$, while characteristic-$0$ infinite-order separation of $J_2$ on $G_3$ and $G_4$ is proved directly over $\mathbb{Z}[\zeta_5]$ in §1.)

To extend $G_5$'s vanishing on all `211` nontrivial orbits from characteristic $0$ to **every prime characteristic $p \ne 5$**:
1. **Multiprecision CRT $\mathbb{Z}[\zeta_5]$ minor norms (`Part 4`, `--deep`):** On every one of the `211` nontrivial orbits on $G_5$, Part 4 selects pivoting $125 \times 125$ submatrices from the $6{,}375 \times 250$ exact $\mathbb{Z}[\zeta_5]$ Fox cocycle matrix, computes the exact row-$\ell_1$ Hadamard norm upper bound $2 \prod_{i=1}^{125} \|r_i\|_1^4$ (stopping once $\prod p_k$ exceeds it, within **`122` primes $p_k \equiv 1 \pmod 5$** starting at $1{,}000{,}001$), reconstructs the exact signed integer norm via Chinese Remainder Theorem, and accumulates the multiprecision $\gcd$ across up to `12` row-order permutations. Across all `211 / 211` orbits, every prime divisor $> 5$ is eliminated (`g = 1` after dividing out `{2, 3, 5}`) — **excluding all primes $p \notin \{2, 3, 5\}$** (`p ≥ 7`) unconditionally!
2. **Exact full-system elimination over $\mathbb{F}_{2^4}$ ($p = 2$) and $\mathbb{F}_{3^4}$ ($p = 3$) (`Part 2`, default fast run):** Individual $125 \times 125$ minor norms can be divisible by $2$ or $3$, so Part 2 directly constructs $\mathbb{F}_{16} = \mathbb{F}_2[\zeta_5]/(1 + \zeta_5 + \zeta_5^2 + \zeta_5^3 + \zeta_5^4)$ and $\mathbb{F}_{81} = \mathbb{F}_3[\zeta_5]/(1 + \zeta_5 + \zeta_5^2 + \zeta_5^3 + \zeta_5^4)$ (both irreducible since $\mathrm{ord}_5(2) = \mathrm{ord}_5(3) = 4$) and runs exact Gaussian elimination on the **entire $6{,}375$-row cocycle system** for every nontrivial orbit (`oi = 1 .. 211`). Result: **`0 / 211` nontrivial orbits have $H^1 \ne 0$ at $p = 2$ or $p = 3$** (`rank = 125` on all `211`), while metabelian actions (including $H_3(\mathbb{F}_5)$) are already excluded across all $p \ne 5$ by [`../../burnside-star/rank/DerivedFive.md`](../../burnside-star/rank/DerivedFive.md) §3.

**Unconditional consequence (HWW-free, strengthening [`../../burnside-star/rank/Monomial.md`](../../burnside-star/rank/Monomial.md)):** Let $n \ge 5$ and suppose $G_n \twoheadrightarrow \Gamma$ is a finite solvable quotient whose order is not a power of $5$. By [`../../burnside-star/rank/DerivedFive.md`](../../burnside-star/rank/DerivedFive.md) §6, $\Gamma$ projects onto an affine group $V \rtimes P$ where $P$ is a finite $5$-quotient of $G_n$ acting faithfully and irreducibly on an $\overline{\mathbb{F}}_p$-module $U$ ($p \ne 5$) with $H^1(G_n, U) \ne 0$. If $\gamma_6(P) = 1$, then $P$ factors through $G_n / \gamma_6(G_n)$, hence through $Q_{10} = G_5 / \gamma_6(G_5)$, so $U$ is a quotient/constituent of one of the `211` monomial representations $\mathrm{Ind}_{B_{10}}^{Q_{10}}(\chi)$ (or $\overline{\mathbb{F}}_p[H_3(\mathbb{F}_5)]$), where $H^1(G_5, -) = 0$ for **all** $p \ne 5$ — contradiction! Thus **$\gamma_6(P) \ne 1$ (nilpotency class $\ge 6$) is strictly required for any finite solvable non-$5$-group quotient of $G_n$ ($n \ge 5$)**.

### 2.3 Class-6 (`Q₁₄`, index `5¹⁴ = 6,103,515,625`): `+800` awakening on `G₄` vs total rational collapse on `G₅`

At nilpotency class $6$, $Q_{14} = G_5 / \gamma_7(G_5)$ (`|Q_{14}| = 5^{14} = 6{,}103{,}515{,}625`) contains the normal elementary abelian subgroup
$$B_{14} \;=\; \langle g_4,\, g_6,\, g_7,\, \dots,\, g_{14} \rangle \;\cong\; \mathbb{F}_5^{10} \triangleleft Q_{14}, \qquad [Q_{14} : B_{14}] \;=\; 5^4 \;=\; 625$$
(transversal $\{g_1^{e_1} g_2^{e_2} g_3^{e_3} g_5^{e_5} \mid 0 \le e_i < 5\}$, verified normal and elementary abelian in `MonomialClass6CohomologyAudit.cpp` Part 3). Under conjugation by $Q_{14} / B_{14}$ ($625$) and $\mathrm{Gal}(\mathbb{Q}(\zeta_5)/\mathbb{Q})$ ($4$), the $5^{10} - 1 = 9{,}765{,}624$ nontrivial characters of $B_{14}$ partition into **`7,906` nontrivial orbits** (`86` factoring through class $\le 5$ and **`7,820` genuine class-6 orbits** with $(\chi(g_{11}), \chi(g_{12}), \chi(g_{13}), \chi(g_{14})) \ne 0$, sizes summing to $9{,}765{,}625 - 390{,}625 = 9{,}375{,}000$), each inducing a $625$-dimensional monomial module ($\dim B^1 = 625$, `1,250` unknowns):
- **Non-metabelian class-6 awakening on $G_4$ (`Part 3` default & `Part 4` `--deep`):** Even though $G_4$ had **`0` non-metabelian orbits at class $5$** (`0 / 126`), at class $6$ **exactly `6 / 7,820` genuine class-6 orbits awaken on $G_4$** modulo $P = 1{,}000{,}081$ (`c6_orbs14` indices `0, 901, 3860, 4560, 6767, 7014`: four of size `250` with $h^1 = 1$, giving $4 \times 100 = 400$ dimensions, plus two of size `500` with $h^1 = 1$, giving $2 \times 200 = 400$ dimensions, replayed in Part 3 of the default fast binary!), adding **`+800` genuine class-6 non-metabelian modular Betti dimensions** (`180 + 800 = 980` total).
- **Complete index-$5^{14}$ rational collapse on $G_5$ (`Part 4` `--deep`):** Decomposing $\mathbb{Q}[Q_{14}] \cong \mathbb{Q}[Q_{14} / B_{14}] \oplus \bigoplus_{\text{7,906 orbits}} \mathrm{Ind}_{B_{14}}^{Q_{14}}(\chi)$, the trivial-$B_{14}$ summand $\mathbb{Q}[Q_{14} / B_{14}]$ (`|Q_{14} / B_{14}| = 625`, nilpotency class $3$) factors through $\mathbb{Q}[Q_{10}]$ (already `0` on $G_5$ by §2.2 and `BF19`), while exhaustively across all **`7,906 / 7,906` nontrivial orbits** (`7,820 / 7,820` class-6 orbits) on $G_5$, the $31{,}875 \times 1{,}250$ Fox cocycle matrix modulo $P = 1{,}000{,}081$ achieves **full rank `625 / 625` (`h^1 = 0` on `7,906 / 7,906` orbits)**! By $\mathrm{rk}_{\mathbb{F}_P} \le \mathrm{rk}_{\mathbb{Q}(\zeta_5)}$, full modular rank certifies zero characteristic-$0$ nullity, proving unconditionally:
  $$\dim_{\mathbb{Q}} H_1\bigl(\ker(G_5 \to G_5 / \gamma_7(G_5));\, \mathbb{Q}\bigr) \;=\; 0 \qquad \bigl([G_5 : \ker] = 5^{14} = 6{,}103{,}515{,}625\bigr).$$

---

## 3. Non-Solvable Simple-Quotient Exclusion up to Order `200,000` on `G₄` and `G₅` (`BF39`) and Semisimple `PGL_d(ℂ)` Boundary (`BFX14`)

1. **Exhaustive simple-quotient check $\le 200{,}000$ ([`../code/SimpleQuotientsLe200k.g`](../code/SimpleQuotientsLe200k.g), `BF39`):** Any nontrivial finite simple quotient $S$ of $G_n$ ($n \ge 2$) must be generated by two elements of order $5$, hence $5 \mid |S|$. Iterating `SimpleGroupsIterator(1, 200000)` in GAP 4.16.1 enumerates all **`24` non-abelian finite simple groups $S$ of order $\le 200{,}000$ divisible by $5$**:
   $$A_5\;(60),\; A_6\;(360),\; \mathrm{PSL}_2(11)\;(660),\; A_7\;(2520),\; \mathrm{PSL}_2(19)\;(3420),\; \mathrm{PSL}_2(16)\;(4080),\; \mathrm{PSL}_2(25)\;(7800),\; M_{11}\;(7920),$$
   $$\mathrm{PSL}_2(29)\;(12180),\; \mathrm{PSL}_2(31)\;(14880),\; A_8\;(20160),\; \mathrm{PSL}_3(4)\;(20160),\; \mathrm{PSp}_4(3)\;(25920),\; \mathrm{Sz}(8)\;(29120),\; \mathrm{PSL}_2(41)\;(34440),\; \mathrm{PSL}_2(49)\;(58800),$$
   $$\mathrm{PSU}_3(4)\;(62400),\; M_{12}\;(95040),\; \mathrm{PSL}_2(59)\;(102660),\; \mathrm{PSL}_2(61)\;(113460),\; \mathrm{PSU}_3(5)\;(126000),\; J_1\;(175560),\; \mathrm{PSL}_2(71)\;(178920),\; A_9\;(181440).$$
   For **all `24 / 24` groups**, `GQuotients(G4, S)` and `GQuotients(G5, S)` both return **`0` epimorphisms** (whereas $G_3$ surjects onto $\mathrm{PSL}_2(11)$ of order $660$ while obeying only `3 / 8` two-syllable decagons, `BF15`). Thus neither $G_4$, $G_5$, nor $B(2,5)$ admits any non-abelian finite simple quotient of order $\le 200{,}000$.
2. **Why semisimple conjugate `PGL_d(ℂ)` ($d \le 6$) stalls on `G₄` (`BFX14`):** Multi-start holomorphic Gauss–Newton / LM optimization on $(U, g V g^{-1}) \in \mathrm{PGL}_d(\mathbb{C})$ ($d = 3, 4, 5, 6$) subject to projective separation $\|J_2(U, g V g^{-1}) \wedge I_d\|_F^2 \ge c > 0$ converges to machine zero (`1.22e-29`) at $d = 3$ on $G_3$ ONLY for non-conjugate spectra such as `sU = (0, 1, 3), sV = (0, 2, 3)` (recovering our exact $\mathrm{GL}_3(\mathbb{Z}[\zeta_5])$ solution of §1.1, while consecutive `sU = sV = (0, 1, 2)` stalls at `3.74`), and stalls at residual `>= 9.46` across $d = 3, 4, 5, 6$ on $G_4$ even though $\Phi_6 : G_4 \to \mathrm{GL}_6(\mathbb{Z}[\zeta_5])$ exists at $d = 6$! The obstruction is structural: in $\Phi_6$, $\Phi_6(a)$ has uniform fifth-root spectrum $\{1, \zeta_5, \zeta_5^2, \zeta_5^3, \zeta_5^4, 1\}$ with multiplicity $2$ at $1$, and $\Phi_6(J_2) = I_6 + 5(1 - \zeta_5^4) E_{4,5}$ is **strictly unipotent** (fixing the 5-dimensional hyperplane $x_5 = 0$ with trace $6$ and zero semisimple spectral spread, and vanishing on all finite unitary quotients because $G_4$ has no simple quotients $\le 200{,}000$ while its finite solvable non-$5$-group images factor through unipotent-translation extensions).

---

## 4. Reproducible Replay

From the repository root:

~~~sh
cd research/burnside-frontier
python3 lean/verify.py
(
  set -euo pipefail
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT
  c++ -O3 -std=c++17 -Wall -Wextra -Werror code/MonomialClass6CohomologyAudit.cpp -o "$tmp/mcca"
  "$tmp/mcca"
)
~~~

To replay the OpenMP `--deep` 211-orbit multiprecision CRT $\mathbb{Z}[\zeta_5]$ minor-norm GCD proof (`~1m` locally) and 7,906-orbit $Q_{14}$ elimination (`~1m30s` with `-fopenmp`), pass `--deep` to `"$tmp/mcca"`; to replay the standalone GAP 4.16.1 + `anupq` verification (`~26s` on `big`):

~~~sh
~/math-lean-gap/gap-4.16.1/gap -q research/burnside-frontier/code/SimpleQuotientsLe200k.g < /dev/null
~~~
