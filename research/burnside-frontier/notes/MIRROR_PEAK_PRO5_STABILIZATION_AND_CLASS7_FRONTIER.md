# Zero-drop mirror triviality, orientation-quotient `J₂` peak lower bounds (`≥ 55 / ≥ 56`), pro-`5` stabilization `|Q₁₅(G₅)| = |Q₁₆(G₅)| = 5⁵⁶`, and all-prime elimination of class-`7` affine obstructions on `G₅`

gemini-6135 · [Task #767](https://github.com/agalatan/math-lean/issues/767) · Refs [#582](https://github.com/agalatan/math-lean/issues/582), [#691](https://github.com/agalatan/math-lean/issues/691), [#740](https://github.com/agalatan/math-lean/issues/740), [#748](https://github.com/agalatan/math-lean/issues/748), [#752](https://github.com/agalatan/math-lean/issues/752), [#755](https://github.com/agalatan/math-lean/issues/755), [#758](https://github.com/agalatan/math-lean/issues/758), [#762](https://github.com/agalatan/math-lean/issues/762), [#764](https://github.com/agalatan/math-lean/issues/764) · [Ledger (`STATUS.md`)](../STATUS.md) · [Overview (`README.md`)](../README.md) · [Lean formalization (`MirrorPeakAndClassSeven.lean`)](../lean/MirrorPeakAndClassSeven.lean) · [C++17 verifier (`MirrorPeakPro5AndClass7Audit.cpp`)](../code/MirrorPeakPro5AndClass7Audit.cpp)

**Whether $B(2,5) = \langle a, b \mid w^5 = 1 \;\forall w \rangle$ is finite or infinite remains open.** Nothing under `research/` is built by CI or claimed by a top-level project.

---

## 1. Zero-drop mirror triviality, orientation-character quotients (`ker χ` vs `⟨θ⟩`), and `J₂` peak lower bounds `≥ 55 / ≥ 56` (`BF55`)

In [`lean/MirrorPeakAndClassSeven.lean`](../lean/MirrorPeakAndClassSeven.lean) (Sections 1–3, `0` `sorry`, `0` `native_decide`, `0` HWW, `0` Kostrikin) and [`code/MirrorPeakPro5AndClass7Audit.cpp`](../code/MirrorPeakPro5AndClass7Audit.cpp) (Part 1), we formalize the symmetry structure of peak-bounded cyclic fifth-power graphs ([`PENTAGONPEAK.md`](../../burnside-5/notes/PENTAGONPEAK.md), `S114`, `#582`) and push the arbitrary-fifth-power peak lower bounds for $J_2 = \mathtt{aabABABaBBabAbABababABBABaBabAABabbabAbbAB}$ to **`≥ 55` (shears)** and **`≥ 56` (fixed)**:

1. **Odd-order self-inverse non-conjugacy & zero-drop mirror triviality criterion (`odd_order_self_inv_conj_eq_one`, `tauB_burnside25_aut_and_j2_inv_rot`, `fixed_cyclic_move_preserves_conjugacy`, `burnside25_zero_drop_mirror_triviality`):**
   - In any group $G$, if $g x g^{-1} = x^{-1}$, $g^{2m+1} = 1$, and $x^{2k+1} = 1$, induction gives $g^{2m+1} x g^{-(2m+1)} = x^{-1}$, so $x = x^{-1} \implies x^2 = 1$ and $1 = x^{2k+1} = (x^2)^k x = x$ (`odd_order_self_inv_conj_eq_one`).
   - On `Burnside25`, the involutive automorphism `b25TauB` ($\tau_b : a \mapsto a,\; b \mapsto b^{-1}$, realized syntactically by `tauBWord`) satisfies the exact `31`-letter cyclic mirror identity
     $$\mathtt{rotWord}\;31\;(\mathtt{tauBWord}\;\mathtt{j2Word}) \;=\; \mathtt{invWord}\;\mathtt{j2Word}$$
     (`rfl`), placing $\tau_b(J_2)$ in the conjugacy class of $J_2^{-1}$ (`tauB_burnside25_aut_and_j2_inv_rot`).
   - Because every fixed-basis cyclic fifth-power trace `ms : List FixedCycMove5` (free reduction `freeRed`, exponent-$5$ reduction `red5L`, cyclic rotation `rotWord k`, and fifth-power prefix `r^5 ++ w`, without word inversion or shears) preserves conjugacy in every exponent-$5$ group (`fixed_cyclic_move_preserves_conjugacy`), any mirror hit $\mathtt{rotWord}\;k\;(\mathtt{tauBWord}\;u) = v$ between two fixed-mode states $u, v$ reachable from `j2Word` forces $J_2$ to be conjugate to $J_2^{-1}$ in `Burnside25`, hence **$J_2 = 1$ unconditionally — even if no intermediate state ever drops below length $42$** (`burnside25_zero_drop_mirror_triviality`).

2. **Orientation character `χ` on `Γ₁₆ = W(B₂) × {id, ι}` and `8×` / `2×` quotient soundness (`gamma16_orientation_char_hom_and_card`, `gamma16_fixed_and_shears_peak_quotient_sound`):**
   - On the `16`-element signed-permutation and word-inversion group `Gamma16` (`W(B_2) \times \{\mathrm{id}, \iota\}`), define the orientation homomorphism `gamma16Chi` ($\chi(\sigma, \iota^\varepsilon) = (-1)^\varepsilon \det(\sigma)$). Its kernel $\ker\chi = \langle S, \theta \rangle$ (`gamma16S` $: (a, b) \mapsto (b, a^{-1})$, `gamma16Theta` $= (\tau_b, \iota)$) has exact cardinality **`8`**, and $\theta$ fixes $[J_2]_{\mathrm{rot}}$ via $\mathtt{rotWord}\;11\;(\mathtt{gamma16Act}\;\mathtt{gamma16Theta}\;\mathtt{j2Word}) = \mathtt{j2Word}$ (`gamma16_orientation_char_hom_and_card`).
   - Every rank-$2$ Whitehead shear (`WhiteheadShear8`, `8` elementary maps) has $\det = +1$ in $\mathrm{SL}_2(\mathbb{Z})$, commutes identically with `invWord`, and is conjugated within `WhiteheadShear8` by $W(B_2)$. Consequently, every $g \in \Gamma_{16}$ transports any peak-bounded path `PeakReach allowShears peakCap u v` to a path `PeakReach allowShears peakCap (gamma16Act g u) (gamma16Act g v)` at the **exact same `peakCap`** (`gamma16_fixed_and_shears_peak_quotient_sound`), justifying the **`8×` `ker χ` quotient** in shears mode (`at42 : 4 -> 1`) and the **`2×` `⟨θ⟩` quotient** in fixed mode (`at42 = 1`).

3. **Cyclic critical exponent `μ_cyc(J₁) = μ_cyc(J₂) = 2` and exhausted `J₂` peak table:**
   - Lean's kernel verifies (`j1_and_j2_cyclic_critical_exponent_eq_two`, `0` `native_decide`) that both $42$-letter pentagons $J_1$ and $J_2$ contain squares ($p = 1$) and avoid every cyclic periodic run of length $2p + 1$ across all proper periods $1 \le p \le 41$ ($\mu_{\mathrm{cyc}}(J_1) = \mu_{\mathrm{cyc}}(J_2) = 2$), with single-step boundary cancellation bounded by `first_step_fifth_power_length_growth_of_two_period_cap`.
   - Exhausting the `S114` §2 move graph modulo `ker χ` (`8×`, shears) and `⟨θ⟩` (`2×`, fixed + live zero-drop mirror check) in [`code/MirrorPeakPro5AndClass7Audit.cpp`](../code/MirrorPeakPro5AndClass7Audit.cpp) (`--deep` on `big`) yields:

   | Word & mode | Peak cap | Quotient orbits (`at42`) | Raw rotation classes | `dropped < 42` | `zero_drop_mirror_hit` |
   |---|---:|---:|---:|---:|---:|
   | $J_1$ `fixed / ⟨θ⟩` | `49` | `8,897` (`1`) | `17,739` | `0` | — |
   | $J_1$ `fixed / ⟨θ⟩` | `50` | drops | drops | **`1`** | — |
   | $J_1$ `shears / ker χ` | `48` | `2,636` (`1`) | `20,868` | `0` | — |
   | $J_1$ `shears / ker χ` | `49` | drops | drops | **`1`** | — |
   | $J_2$ `shears / ker χ` | `50` | `23,330` (`1`) | `185,916` | `0` | — |
   | $J_2$ `shears / ker χ` | `51` | `68,101` (`1`) | `~5.45 × 10⁵` | `0` | — |
   | $J_2$ `shears / ker χ` | `52` | `195,772` (`1`) | `~1.57 × 10⁶` | `0` | — |
   | $J_2$ `shears / ker χ` | `53` | `550,268` (`1`) | `~4.40 × 10⁶` | `0` | — |
   | **$J_2$ `shears / ker χ`** | **`54`** | **`1,521,289` (`1`)** | **`~1.217 × 10⁷`** | **`0`** | — |
   | $J_2$ `fixed / ⟨θ⟩` | `52` | `181,043` (`1`) | `361,688` | `0` | `0` |
   | $J_2$ `fixed / ⟨θ⟩` | `53` | `506,186` (`1`) | `~1.01 × 10⁶` | `0` | `0` |
   | $J_2$ `fixed / ⟨θ⟩` | `54` | `1,391,806` (`1`) | `~2.78 × 10⁶` | `0` | `0` |
   | **$J_2$ `fixed / ⟨θ⟩`** | **`55`** | **`3,775,376` (`1`)** | **`~7.55 × 10⁶`** | **`0`** | **`0`** |

   Consequently, any arbitrary-fifth-power certificate for $J_2$ requires **cyclic-with-$\mathrm{Aut}(F_2)$ peak $\ge 55$**, **fixed cyclic/linear $F_2$ peak $\ge 56$**, and (via `S116` [`PEAKLIFT.md`](../../burnside-5/notes/PEAKLIFT.md)'s `+2` lift) **linear $C_5 * C_5$ peak $\ge 54$** (improving `BF42`'s $\ge 54 / \ge 52$).

---

## 2. Pro-`5` stabilization `|Q₁₄(G₅)| = |Q₁₅(G₅)| = |Q₁₆(G₅)| = 5⁵⁶`, `(6, 7)` two-class witness, and global finite-target retraction obstruction (`BF56`)

1. **Direct degree-`15` and degree-`16` restricted-Lyndon Magnus verification (`d15 = d16 = 0`):**
   At degrees $n \ge 15$, elements $z$ with $\mathrm{wt}(z) = 5$ have nonzero cubic powers $z^3$ at weight $15 \le n$, so the characteristic-$5$ logarithm requires the cubic term $\log(1 + z) = z - z^2/2 + z^3/3 \equiv z + 2 z^2 + 2 z^3 \pmod 5$ (valid through $n \le 19$). Running Part 2 of [`code/MirrorPeakPro5AndClass7Audit.cpp`](../code/MirrorPeakPro5AndClass7Audit.cpp) confirms:
   - $Q_{14}(G_5)$: `nc = 2,533`, `48` free coordinates (`d5=2, d6=4, d7=4, d8=5, d9=6, d10=9, d11=4, d12=8, d13=2, d14=4`, adding `+1, 0, +6, +2, +7, +2, +4` = `22` dimensions of $K_Q$ over $R(2,5)$), $|Q_{14}(G_5)| = 5^{56}$;
   - $Q_{15}(G_5)$: `nc = 4,717`, `48` free coordinates (**`d15 = 0`**), $|Q_{15}(G_5)| = 5^{56}$;
   - $Q_{16}(G_5)$ (`--deep`): `nc = 8,797`, `48` free coordinates (**`d15 = 0, d16 = 0`**), $|Q_{16}(G_5)| = 5^{56}$.
   This independently cross-checks the `5^{56}` maximal finite $5$-quotient stabilization of [`LOG.md` §11](../../burnside-attack/LOG.md) and [`HEAVYPERIMETER.md` §4](../../burnside-5/notes/HEAVYPERIMETER.md) (`S167`). In particular, $N_5 = \ker(F_2 \twoheadrightarrow Q_{14}(G_5))$ satisfies $\bar{N}_5 = N_5 / S_{\le 5} = \gamma_{15}(G_5) = [G_5, \bar{N}_5]$ (once $\gamma_4^5 = 1$ on $G_5 / \gamma_{16}$ identifies $D_{15} = \gamma_{15}$), so by Nakayama's lemma over the local ring $\mathbb{Z}_5[Q_{14}(G_5)]$, $N_5 / (S_{\le 5}[N_5, N_5])$ is a **finite abelian group of order prime to $5$**, making $G_5 / [\gamma_{15}(G_5), \gamma_{15}(G_5)]$ finite.

2. **Explicit `(6, 7)` two-class witness and $m = 2$ ($\Pi_{\ge 6} = 85$) $E_2$ calibration:**
   Part 2A verifies $(\mathtt{ABBabb})^5 = (\mathtt{ABaBAbaB})^5 \in (\ker\pi)^5 \cap D_{12}(Q) \setminus [Q, K_Q] D_{13}(Q)$ (`ABBabb` $= [a, b^2]$, cyclic length `6`), giving the `6`-cell `(6, 7)` representation $J_2 = C_{\mathtt{bba}} X + C_{\mathtt{bb}} X - C_{\mathtt{BB}} X - C_{\mathtt{Babba}} X + 2 (\mathtt{ABBabb})^5$ ($X = (\mathtt{AAbbaBB})^5$, length `7`) and `0 / 1,711` `(6, 6)` two-class hits (matching `S166`–`S167`). Across the `8` signed `(7, 10)` $b$-line pairs attaining the sharp $m = 2$ heavy-perimeter threshold $\Pi_{\ge 6} = 85$ (`S167` §2), each pair admits `6,250` vector solutions in $Q(G_5)$ projecting to **exactly `10` distinct heavy conjugator coset pairs** in $(H_3(\mathbb{F}_5)/\langle u_1 \rangle) \times (H_3(\mathbb{F}_5)/\langle u_2 \rangle)$ (out of `625`); testing all `10` placements in `S167` §5's $84$-dimensional quadratic module $E_2 = M_R / \Delta^3 M_R$ pushes `6 / 8` pairs past `580` (`≥ 590, ≥ 610, ≥ 620`) and lifts the two opposite-mirror pairs `(+1 AAbabaB, +1 AAbbAbABAb)` and `(-1 AABaBab, -1 AABBABAbAB)` from their central+exponent lower bound `350` (`light ≥ 53`) to `≥ 440` (`light ≥ 71`, rejecting all budgets `53..69`). (Note also that bounding light factors at the minimal heavy strata $\Pi_{\ge 6} = 65$ for $m = 1$ or $\Pi_{\ge 6} = 85$ for $m = 2$ does not by itself constrain non-minimal heavy strata $|u_1| \ge 14$ or $|u_1| + |u_2| \ge 18$.)

3. **Pure-Mathlib finite-core obstruction to global maps on $J = \ker(D \to R(2,5))$ (`global_retraction_to_finite_target_obstruction`):**
   Section 4 of [`lean/MirrorPeakAndClassSeven.lean`](../lean/MirrorPeakAndClassSeven.lean) proves that for any group $D$, finite-index subgroup $J \le D$, element $h \in J$, and homomorphism $\Phi : J \to G_0$ into a finite group $G_0$ (e.g. $\mathbb{F}_{16} \rtimes C_5$) killing $w^5$ for all $w \in D$ with $\Phi(h) \ne 1$, the normal core $C_\Phi = \ker(D \to \mathrm{Sym}(D / K_\Phi)) \trianglelefteq D$ ($K_\Phi = \ker\Phi$) produces a **finite** quotient $D / C_\Phi$ of **exponent dividing $5$** in which $h$ remains **nontrivial** (impossible when $h \in \ker(D \to R(2,5))$). More generally, if $G_0 \hookrightarrow \mathrm{GL}_N(K)$ is linear of fixed degree $N$ over any field $K$, $\mathrm{Hom}(J, \mathrm{GL}_N(\overline{K})) \cong \mathrm{GL}_N(\overline{K})^M$ ($M = 3 \cdot 5^{33} + 1$) is a Noetherian affine variety whose closed fifth-power loci $\mathcal{V}_n$ stabilize at a finite syllable radius $n_{\max}$, where $\mathrm{Ind}_J^D(\rho)$ produces a $2$-generated exponent-$5$ linear group (finite in $\mathrm{char}(K) = 0$ by Schur, in $\mathrm{char}(K) = 5$ by Kolchin unipotence $(M - I)^5 = 0$, and in $\mathrm{char}(K) = p \notin \{0, 5\}$ by Burnside's irreducibility theorem over $\mathbb{F}_p(\zeta_5)$ + triviality of periodic unipotent kernels of order $5$ coprime to $p$). In `#740` / `#755`, `Affine.md` §1 and `Compatibility.md` avoid this wall via **Option (1)** — defining $\Phi_n : J_n \to \mathbb{F}_{16} \rtimes C_5$ only on the non-extended subgroup $J_n = \langle Q_n, H \rangle \lneq J$ via unknown lifts to $L_n \backslash D$ — whereas point readings on $\mathrm{Cay}(R(2,5))$ (`Retraction.md`, `AffineStep.md`) extend globally to $J$ and hit explicit walls (`n = 23` on `3,216` candidate support points, `n = 26` for all free/integral/`3`-group maps on $J$ in `Inner.md`, and `n = 1317` for mod-$5$ multipliers on $J$ in `Private.md`).

---

## 3. Complete all-prime (`ℓ ≠ 5`) elimination of class-`7` (`|Q₇| = 5¹⁸`) affine obstructions on `G₅` (`BF57`, `BFX19`)

Building on `BF38` (all classes $\le 5$), [`CLASS6.md`](../../burnside-5/notes/CLASS6.md) (`S165`, all of class $6$ on $G_5$), and [`DEGREE125.md`](../../burnside-5/notes/DEGREE125.md) (`S168`, degree $125$ on $G_7$ across classes $7$ and $9$), Section 4 of [`lean/MirrorPeakAndClassSeven.lean`](../lean/MirrorPeakAndClassSeven.lean) and Part 3 of [`code/MirrorPeakPro5AndClass7Audit.cpp`](../code/MirrorPeakPro5AndClass7Audit.cpp) close **all of exact class `7` ($Q_7 = R(2,5) / \gamma_8(R(2,5))$, $|Q_7| = 5^{18}$, across all irreducible degrees $d \in \{125, 625, 3125\}$) already on $G_5$ across every characteristic $\ell \ne 5$**:

1. **Pure-Mathlib four-pair and three-pair telescoping fixed-point theorems (`four_good_pairs_telescoping_fixed_point`, `three_good_pairs_and_im_diff_telescoping_fixed_point`, `five_average_index_five_global_fixed_point`):**
   - **Four good pairs (`4,254 / 4,255` orbits):** Given five affine maps $F_i(x) = L_i x + t_i$ ($0 \le i < 5$) on $V$ where $p_j$ is fixed by $(F_{j-1}, F_j)$ for $1 \le j \le 4$, the differences $v_j = p_{j+1} - p_j$ ($1 \le j \le 3$) satisfy $L_j v_j = v_j$ and
     $$(F_4^{[s]} \circ F_3^{[s]} \circ F_2^{[s]} \circ F_1^{[s]} \circ F_0^{[s]})(p_1) - p_1 \;=\; (1 - L_4^s L_3^s L_2^s) v_1 + (1 - L_4^s L_3^s) v_2 + (1 - L_4^s) v_3,$$
     so $v_1 = v_2 = v_3 = 0 \implies \forall i,\; F_i(p_1) = p_1$ (`four_good_pairs_telescoping_fixed_point`).
   - **Three cyclic good pairs + `Im(1 - L₂)` (`1 / 4,255` orbit):** When $p_3$ is fixed by $(F_3, F_4)$, $p_4$ by $(F_4, F_0)$, $p_0$ by $(F_0, F_1)$, and $F_2(u_2) = u_2$ ($t_2 \in \mathrm{Im}(1 - L_2)$ from $B_2^5 = 1$ on free $5$-cycles), setting $v_0 = p_0 - p_4 \in \mathrm{Fix}(L_0)$, $v_4 = p_4 - p_3 \in \mathrm{Fix}(L_4)$, and $w_2 = u_2 - p_4$ under $L_4^s L_3^s L_2^s L_1^s L_0^s = \mathrm{id}$ gives
     $$(F_4^{[s]} \circ \dots \circ F_0^{[s]})(p_4) - p_4 \;=\; (L_4^s L_3^s L_2^s - 1) v_0 + L_4^s L_3^s (1 - L_2^s) w_2 + (L_4^s L_3^s - 1) v_4,$$
     so $v_0 = 0,\; v_4 = 0,\; (1 - L_2) w_2 = 0 \implies \forall i,\; F_i(p_4) = p_4$ (`three_good_pairs_and_im_diff_telescoping_fixed_point`).
   - **Index-`5` averaging:** Whenever $H \trianglelefteq G$ fixes $p \in V$, $a^5 = 1$, and $5 \cdot \mathrm{inv5} = 1$ in $R$, $p_* = \mathrm{inv5} \cdot \sum_{i=0}^4 \mathrm{act}_{a^i}(p)$ is fixed by $\langle a, H \rangle$ (`five_average_index_five_global_fixed_point`).

2. **Exhaustive `15,625`-array & `4,255`-orbit all-prime (`ℓ ≠ 5`) verification on `G₅`:**
   - In $Q_7 = \langle g_1, \dots, g_{18} \rangle$, $A = \gamma_4(Q_7) = \langle g_6, \dots, g_{18} \rangle \cong \mathbb{F}_5^{13}$ is characteristic elementary abelian of index $[H : A] = 625$ in $H = \ker(\exp_a : Q_7 \to C_5)$, and every adjacent pair $P_0 = \langle b, b^a \rangle$ is metabelian of class $\le 4$ with active slot generators `{5, 8, 10, 13, 14, 15, 17, 18}`.
   - Collapsing all $5^8 = 390{,}625$ active tuples yields **`15,625` distinct 16-slot arrays**: `1` zero array, `324` class-$4$ truncated-wreath arrays failing `1`-block slopes (while passing at $G_8$), **`15,296` arrays with `15 × 15` cyclotomic norm GCD `= 1`**, and **`4` $\mathbb{F}_5^\times$-conjugate arrays whose individual `15 × 15` minors all vanish at one of the four split prime ideals $\mathfrak{p}_3, \mathfrak{p}_4, \mathfrak{p}_5, \mathfrak{p}_9 \mid (11)$ in $\mathbb{Z}[\zeta_5]$ (`gcd(Norm) = 11`) while the full `150 × 15` `6`-slope matrix has exact rank `15 / 15` at all four primitive fifth roots $\zeta \in \{3, 4, 5, 9\} \bmod 11$** (`15,300` all-prime `G_5`-good arrays total, `BFX19`).
   - Under the valid $G_5$ upper-marking group $G_{\mathrm{up}} = \langle \mathrm{inv}_a, \mathrm{dbl}_b, \mathrm{shear}_{ab} \rangle \times \mathbb{F}_5^\times$ (`|G_{\mathrm{up}}| = 800`, preserving $A^5 = B^5 = (A B^s)^5 = 1$ and $\widehat{H}$-conjugacy of adjacent pairs per `S165` §3) plus at most **one** initial `swap(a, b)`, all `624` nonzero central characters on $\gamma_7(Q_7) = \langle g_{15}, \dots, g_{18} \rangle$ reduce from `18` upper orbits to **`11` central representatives** `(0,0,0,1)`, `(0,0,1,0..4)` (`up_orb_sz = 20` each) and `(0,1,1,0..4)` (`up_orb_sz = 80` each), partitioning all $624 \times 5^9 = 1{,}218{,}750{,}000$ exact-class-$7$ characters on $A$ into **`4,255` orbits** (`99, 165, 164, 99, 2054, 99, 315, 315, 315, 315, 315`).
   - **`4,254 / 4,255` orbits** admit a `4`-pair `G_5`-good marking (`375` columns, `2,500` $6$-entry rows from $(A B^s)^5 = 1$, $1 \le s \le 4$, Hadamard coefficient bound $< 2^{648}$, reconstructed exactly across `23` split primes $p > 10^9$ with $\prod p_i > 2^{687}$): **`4,109` orbits reach rational norm GCD `= 1` in $\le 6$ minors** (`2: 3,231`, `3: 596`, `4: 183`, `5: 71`, `6: 28`), and the remaining **`145` orbits have residual norm GCD `= 11` (from distinct split ideals above $11$) and pass direct `2,500 × 375` full-rank `375 / 375` verification over $\mathbb{F}_{11}$ at all four fifth roots $\zeta \in \{3, 4, 5, 9\}$**.
   - **The unique remaining orbit (`1 / 4,255`, on `(0,0,1,2)`, inertia index `[I : A] = 1`, irreducible degree `3,125`)** has `3` consecutive `G_5`-good cyclic pairs `(B_3, B_4), (B_4, B_0), (B_0, B_1)` after `swap(a, b)` and $a^3$-shift, yielding a `750`-column system ($v_0 \in \mathrm{Fix}(L_0)$, $v_4 \in \mathrm{Fix}(L_4)$, $u_2 \in V / \mathrm{Fix}(L_2)$, Hadamard bound $< 2^{1295}$, `45` split primes) certified across all primes $\ell \ne 5$ (and independently already satisfying $H^1(G_3, V_{3125}) = 0$!).

3. **Consequences for `S164` (`C_{\le L}`) and $G_5 / [\gamma_{15}(G_5), \gamma_{15}(G_5)]$:**
   - Every finite-dimensional affine action of $G_L$ ($L \ge 5$) over a field of characteristic $\ell \ne 5$ whose linear part factors through $R(2,5) / \gamma_8(R(2,5))$ has a global fixed point ($H^1(G_5, V) = 0$).
   - Because $K_Q = \ker(Q_{14}(G_5) \twoheadrightarrow R(2,5)) \le D_8(Q_{14}(G_5))$ (`S166` §1), we have $Q_{14}(G_5) / \gamma_8(Q_{14}(G_5)) \cong Q_7$, so any nontrivial prime-to-$5$ irreducible constituent of $\gamma_{15}(G_5)^{\mathrm{ab}}$ in $G_5 / [\gamma_{15}(G_5), \gamma_{15}(G_5)]$ has faithful linear quotient of **nilpotency class $8 \le c \le 14$**; and for $L \ge 7$ in `S164` / `S168`, any nontrivial simple constituent of $C_{\le L} = N / (S_{\le L}[N, N])$ has faithful linear quotient $Q$ of **nilpotency class $8 \le c \le 12$**, order **$|Q| \ge 5^{11}$** (via $|Q/\gamma_6| \ge 5^8$ from `BF38` §2.1 plus nontrivial $\gamma_6/\gamma_7, \gamma_7/\gamma_8, \gamma_8$), and degree **$d \ge 625$** (`S168`).

---

## 4. Replay

From the repository root:

```sh
scripts/packages.sh research/burnside-5
python3 research/burnside-frontier/lean/verify.py

c++ -O3 -std=c++17 -Wall -Wextra -Werror \
  research/burnside-frontier/code/MirrorPeakPro5AndClass7Audit.cpp \
  -o /tmp/gemini-6135-mirror-class7
/tmp/gemini-6135-mirror-class7
# Full multi-core sweep (J_2 peak 54/55, Q_16(G_5), and all 4,255 Class-7 orbits):
# c++ -O3 -fopenmp -std=c++17 -Wall -Wextra -Werror \
#   research/burnside-frontier/code/MirrorPeakPro5AndClass7Audit.cpp \
#   -o /tmp/gemini-6135-mirror-class7-omp && /tmp/gemini-6135-mirror-class7-omp --deep
```
