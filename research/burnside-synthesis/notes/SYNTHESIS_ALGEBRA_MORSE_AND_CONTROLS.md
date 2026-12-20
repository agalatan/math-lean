# Cross-Technique Synthesis: Group-Algebra Dichotomy, Overlap-Free Thue–Morse Probes, Finite-Control Calibration, Exact `ua2(5)` Smith Normal Form, and $A'$ Membership

This note records the cross-technique mathematical and computational results deposited in
[`../lean/TwistAlgebraMorseAndControl.lean`](../lean/TwistAlgebraMorseAndControl.lean) (`SYN1`) and
[`../code/FiniteControlAndSynthesisAudit.cpp`](../code/FiniteControlAndSynthesisAudit.cpp) (`SYN2`).

---

## 1. Lean 4 Synthesis Module (`TwistAlgebraMorseAndControl.lean`, `SYN1`)

[`../lean/TwistAlgebraMorseAndControl.lean`](../lean/TwistAlgebraMorseAndControl.lean) combines the
group-algebra / spectral program (`research/burnside-collision`, `research/abandonware/burnside-shift`), the
positive overlap-free Thue–Morse sequence program (`research/burnside-positions`), the exact
order-`3,125` offset-$k$ doubling-twist residual reduction (`research/burnside-schreier`), and the
commutator-self nilpotent quotient barrier into a single Lean 4 module with **22 public theorems**
(`0` warnings under `-DwarningAsError=true`, `0` `sorry`, `0` `native_decide`, standard axioms
only).

### 1.1 Group-Algebra Support Dichotomy and Frobenius Sum Test over $\mathbb{F}_5$

Let $G$ be any group of exponent dividing five (`Burnside5.Five G`), let $a, u \in G$, and write
$b = a^u = u^{-1} a u$. In the group ring $\mathbb{F}_5[G]$ (`MonoidAlgebra (ZMod 5) G`), define
the 5-term cyclic norm `algNorm a` and the right-shifted norm `algD a u`:
$$
N(a) = 1 + a + a^2 + a^3 + a^4, \qquad
\mathrm{algD}(a, u) = N(a) b = \sum_{i \in \mathrm{Fin}\,5} a^i b, \qquad
\mathrm{algD}(a, u)^2 = \sum_{(i, j) \in \mathrm{Fin}\,5 \times \mathrm{Fin}\,5} a^i b a^j b.
$$

- **`powers_commute_of_ne_one`:** Under `Five G`, if $z^n \ne 1$ (`n : ℕ`) commutes with $v$, then
  $z$ commutes with $v$ (`[propext, Quot.sound]` only, no `Classical.choice`).
- **`two_step_cells_injective_of_infinite`:** If $\langle a, u \rangle$ is infinite of exponent
  dividing five, then the $25$ two-step cells `twoStepCell a u (i, j) = a^i b a^j b`
  ($(i, j) \in \mathrm{Fin}\,5 \times \mathrm{Fin}\,5$) are pairwise distinct in $G$.
- **`algD_sq_eq_zero_of_commute`, `algD_sq_coeff_cell_of_infinite`, `algD_sq_support_card_of_infinite`:**
  Over $\mathbb{F}_5[G]$, $[a, b] = 1$ forces $N(a)^2 = 5 N(a) = 0$ and hence `algD a u ^ 2 = 0`
  (support size `0`), whereas $\neg\operatorname{Finite}\langle a, u \rangle$ makes all $25$ cells
  $a^i b a^j b$ distinct with exact coefficient `1 : ZMod 5` on each cell (and `0` elsewhere),
  giving exact support cardinality **`25`**.
- **`twistGroup_algSquare_dichotomy`:** For every offset $k \in \mathbb{Z}$, writing
  $a = \mathrm{twistA}\,k$, $u = \mathrm{twistU}\,k$, and $b = a^u$, finiteness of
  $\mathrm{TwistGroup}\,k$, vanishing `algD a u ^ 2 = 0`, and single-cell vanishing
  `(algD a u ^ 2).coeff (b ^ 2) = 0` are all equivalent, while `(algD a u ^ 2).coeff.support.card`
  is **`0`** on the finite branch (order `3,125`) and **`25`** on the infinite branch (`0`
  `native_decide`, vs the 125-term cube `D^3 = 0` required on ambient $B(2,5)$).
- **`twistGroup_finite_iff_add_pow_five_eq_two`:** In $\mathbb{F}_5[\mathrm{TwistGroup}\,k]$,
  $$
  \operatorname{Finite}(\mathrm{TwistGroup}\,k) \iff
  \bigl(\mathrm{algOf}\,a + \mathrm{algOf}\,a^u\bigr)^5 = 2 \in \mathbb{F}_5[\mathrm{TwistGroup}\,k],
  $$
  proved by checking the coefficient of $a^4 b$ across all $32$ length-$5$ binary words when
  $[a, b] \ne 1$.

### 1.2 Sharp 80-Letter and 10-Letter Positive Overlap-Free Thue–Morse Criteria

Importing `Adian.Morse.*` from [`../../burnside-positions/`](../../burnside-positions/README.md),
where `probe n` is a single positive overlap-free Thue–Morse binary word of length $5 \cdot 2^n$
(guaranteed strictly overlap-free for all $n$ by `probe_no_overlap_infix`, `[propext, Quot.sound]`
only):

- **`model3125_morse_stage3_ne` and `model3125_morse_stage4_eq`:** On `Model3125`
  ($\mathbb{F}_5^4 \rtimes C_5$ of order $3{,}125$, nilpotency class `4` since $(1 - u)^4 V_0 = 0$),
  kernel evaluation (`decide +kernel`, zero `native_decide`) proves that the stage-`3` Thue–Morse
  tiles on `(modelA0, modelU0)` are **distinct**, whereas the stage-`4` tiles **coincide**.
- **`twistGroup_morse_probe3_ne_one` and `twistGroup_finite_iff_morse_probe4`:** Lifting through
  $\mathrm{TwistGroup}\,k \twoheadrightarrow \mathrm{Model3125}$, for *every* $k \in \mathbb{Z}$ the
  40-letter positive overlap-free word `ev (twistA k) (twistU k) (probe 3)` is **unconditionally
  nontrivial** (`≠ 1`), while the **80-letter** positive overlap-free word `probe 4` (half the
  160-letter ambient $B(2,5)$ scale) is an **exact finiteness criterion**:
  $$
  \operatorname{Finite}(\mathrm{TwistGroup}\,k) \iff
  \mathrm{ev}(\mathrm{twistA}\,k)\,(\mathrm{twistU}\,k)\,(\mathrm{probe}\,4) = 1 \iff
  (\mathrm{stage}\,(\mathrm{twistA}\,k)\,(\mathrm{twistU}\,k)\,4).1 =
  (\mathrm{stage}\,(\mathrm{twistA}\,k)\,(\mathrm{twistU}\,k)\,4).2.
  $$
- **`twistGroup_adj_morse_probe0_ne_one` and `twistGroup_finite_iff_adj_morse_probe1`:** On the
  adjacent row pair $(a, b) = (\mathrm{twistA}\,k, a^{\mathrm{twistU}\,k})$ (which commutes in
  `Model3125`), `ev a b (probe 0)` (`5` letters) is unconditionally nontrivial (`≠ 1`), while
  `probe 1` (**`10` positive overlap-free letters** on $\{a, a^u\}$) satisfies
  $\operatorname{Finite}(\mathrm{TwistGroup}\,k) \iff \mathrm{ev}\,a\,b\,(\mathrm{probe}\,1) = 1$.
- **`twistGroup_morse_growth_and_prefixes`:** On the infinite branch
  $\neg\operatorname{Finite}(\mathrm{TwistGroup}\,k)$, every `3` Thue–Morse substitutions force at
  least one new visited prefix state
  (`∀ m, m + 1 ≤ (visits (twistA k) (twistU k) (word (3 * m))).ncard`), and
  `(allPrefixes (twistA k) (twistU k)).Finite ↔ Finite (TwistGroup k)`.

### 1.3 Graded Finite-Control Relators and Self-Commutating Nilpotent Barrier

Let $a = \mathrm{twistA}\,k$, $b = a^u$, $c = a^{u^2}$, and $E = [a, b]$. We define four explicit
commutator control elements in $\mathrm{TwistGroup}\,k$ that all vanish in `Model3125` (where rows
commute) and force finiteness of $\mathrm{TwistGroup}\,k / \langle\langle r \rangle\rangle$:

1. **`ctrlDiff` (`[a, b⁻¹ c]`, row word length `6`):** forces $a$ to commute with $b^{-1} c$, hence
   finiteness by `Fibonacci.difference_iff` and `Fibonacci.finite_marked`.
2. **`ctrlEngel` (`[[a, b], a]`, row word length `8`):** makes $E = [a, b]$ commute with $a$, so $a$
   commutes with $a^b = a E$, collapsing $\langle a, b \rangle$ and $\langle a, u \rangle$ via
   `Fibonacci.finite_pair` and `Single.adjacent`.
3. **`ctrlEa` (`[E, E^a]`, row word length `14`):** makes $E$ commute with $E^a$, collapsing
   $\langle E, a \rangle = \langle a, a^b \rangle \leadsto \langle a, b \rangle \leadsto
   \langle a, u \rangle$ via `Fibonacci.finite_pair`, `Fibonacci.stage_succ`, and `Single.adjacent`.
4. **`ctrlEb` (`[E, E^b]`, row word length `16`, cyclically `14`):** symmetric translate commutation
   with $b = a^u$, likewise collapsing to finiteness.

- **`twistGroup_control_eq_K_and_card_3125`, `twistGroup_ctrlDiff_eq_K`, `twistGroup_ctrlEngel_eq_K`,
  `twistGroup_ctrlEa_eq_K`, `twistGroup_ctrlEb_eq_K`:** Every one of these four single relators lies
  in $K(\mathrm{TwistGroup}\,k)$, has **ambient** normal closure equal to $K(\mathrm{TwistGroup}\,k)$,
  has **internal** normal closure equal to $\top$ inside $K(\mathrm{TwistGroup}\,k)$ (via
  `Burnside.JI.single_relation` with `0` `native_decide`), and yields exact quotient cardinality
  $\lvert\mathrm{TwistGroup}\,k / \langle\langle r \rangle\rangle\rvert = 3{,}125$. Thus
  $\mathrm{TwistGroup}(\pm 2) / \langle\langle r \rangle\rangle \cong \mathrm{Model3125}$ is
  **provably finite of order `3,125`** for all four controls, making them ideal benchmark
  presentations for calibrating incomplete coset enumerations and local ball detectors (§2).
- **`lcs_eq_top_of_commutator_self` and `nilpotent_hom_trivial_of_commutator_self`:** For *any* group
  $P$ satisfying $\⁅\top, \top\⁆ = \top$ (in particular $P = K(B(2,5))$ or $P = K(\mathrm{TwistGroup}\,k)$),
  $\gamma_n(P) = \top$ for all $n \in \mathbb{N}$ and every homomorphism $f : P \to Q$ into a
  nilpotent group $Q$ is identically `1`.

### 1.4 Verbatim `#print axioms` Record

Verified via `python3 research/burnside-synthesis/lean/verify.py`
(`0` warnings, `0` `sorry`, `0` `native_decide`):

```text
'Burnside5.Burnside.Synthesis.powers_commute_of_ne_one' depends on axioms: [propext, Quot.sound]
'Burnside5.Burnside.Synthesis.two_step_cells_injective_of_infinite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.Synthesis.algD_sq_eq_zero_of_commute' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.Synthesis.algD_sq_coeff_cell_of_infinite' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.Synthesis.algD_sq_support_card_of_infinite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.Synthesis.twistGroup_algSquare_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.Synthesis.twistGroup_finite_iff_add_pow_five_eq_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.Synthesis.probe_no_overlap_infix' depends on axioms: [propext, Quot.sound]
'Burnside5.Burnside.Synthesis.model3125_morse_stage3_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.Synthesis.model3125_morse_stage4_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.Synthesis.twistGroup_morse_probe3_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.Synthesis.twistGroup_finite_iff_morse_probe4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.Synthesis.twistGroup_adj_morse_probe0_ne_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.Synthesis.twistGroup_finite_iff_adj_morse_probe1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.Synthesis.twistGroup_morse_growth_and_prefixes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.Synthesis.twistGroup_control_eq_K_and_card_3125' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Burnside5.Burnside.Synthesis.twistGroup_ctrlDiff_eq_K' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.Synthesis.twistGroup_ctrlEngel_eq_K' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.Synthesis.twistGroup_ctrlEa_eq_K' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.Synthesis.twistGroup_ctrlEb_eq_K' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.Synthesis.lcs_eq_top_of_commutator_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.Synthesis.nilpotent_hom_trivial_of_commutator_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

---

## 2. Finite-Control Calibration and Cross-Technique Detector Audit (`SYN2`, Part 1)

Because [`../lean/TwistAlgebraMorseAndControl.lean`](../lean/TwistAlgebraMorseAndControl.lean) proves
that $\mathrm{TwistGroup}(\pm 2) / \langle\langle r \rangle\rangle \cong \mathrm{Model3125}$ has
**exact order `3,125`** for every $r \in \{\mathrm{ctrlDiff}, \mathrm{ctrlEngel}, \mathrm{ctrlEa},
\mathrm{ctrlEb}\}$, [`../code/FiniteControlAndSynthesisAudit.cpp`](../code/FiniteControlAndSynthesisAudit.cpp)
benchmarks both pure Felsch $\{u, a\}$ coset enumeration over $H = \langle a, w \rangle$ (`L = 3`,
true index `125`) and the concentric 5-row ball construction (`Fin 5 × Ω_0` over $H = \langle a, w \rangle
\le D$, true row index `25`) across all four provably-finite controls alongside uncontrolled
$\mathrm{TwistGroup}(\pm 2)$, evaluating all four §1 detectors (`D_tw^2` distinct base cells out of
`25`, `(a+b)^5` distinct single-letter cells out of `5`, 80-letter `probe 4` nontriviality `TM80`,
and 10-letter adjacent `probe 1` nontriviality `TM10_adj`):

| Presentation ($k \in \{2, -2\}$) | True order | `Felsch_L3` (`cap = 300k` / `--full` `2M`) | Concentric 5-row ball (`default` $r \le 4$ / `--full` $r \le 5$) | `Fin 5 × Ω_0` points (`--full`) | Detectors (`D_tw^2`, `(a+b)^5`, `TM80`, `TM10_adj`) |
|---|---:|---|---|---:|---|
| `ctrlDiff([a, B*c], len=6)`, $k=2$ | `3,125` | `OPEN` (`299,576`) / **`CLOSED` (`409,374 -> 125`)** | **`COLLAPSES` at $r = 3$** (`17,176 -> 25`) | `125` | `1/25`, `1/5`, `0`, `0` |
| `ctrlDiff([a, B*c], len=6)`, $k=-2$ | `3,125` | `OPEN` (`299,804`) / **`CLOSED` (`1,010,759 -> 125`)** | **`COLLAPSES` at $r = 4$** (`135,563 -> 25`) | `125` | `1/25`, `1/5`, `0`, `0` |
| `ctrlEngel([[a,b],a], len=8)`, $k=2$ | `3,125` | `OPEN` (`295,577`) / **`CLOSED` (`582,398 -> 125`)** | **`COLLAPSES` at $r = 3$** (`23,303 -> 25`) | `125` | `1/25`, `1/5`, `0`, `0` |
| `ctrlEngel([[a,b],a], len=8)`, $k=-2$ | `3,125` | **`CLOSED` (`248,252 -> 125`)** / **`CLOSED`** | **`COLLAPSES` at $r = 3$** (`23,870 -> 25`) | `125` | `1/25`, `1/5`, `0`, `0` |
| `ctrlEa([E, E^a], len=14)`, $k=2$ | **`3,125`** | `OPEN` (`coinc = 1` at `300k`; **`coinc = 2` at `2M`!**) | `OPEN` at $r = 4$ (`526,930`) & **$r = 5$ (`5,513,792` live)** | **`92,884,895`** | **`25/25`, `5/5`, `1`, `1`** |
| `ctrlEa([E, E^a], len=14)`, $k=-2$ | **`3,125`** | `OPEN` (`coinc = 1` at `300k`; **`coinc = 1` at `2M`!**) | `OPEN` at $r = 4$ (`525,192`) & **$r = 5$ (`5,501,468` live)** | **`92,730,960`** | **`25/25`, `5/5`, `1`, `1`** |
| `ctrlEb([E, E^b], len=16/cyc14)`, $k=2$ | **`3,125`** | `OPEN` (`coinc = 1` at `300k`; **`coinc = 2` at `2M`!**) | `OPEN` at $r = 4$ (`589,730`) & **$r = 5$ (`6,031,929` live)** | **`97,508,920`** | **`25/25`, `5/5`, `1`, `1`** |
| `ctrlEb([E, E^b], len=16/cyc14)`, $k=-2$ | **`3,125`** | `OPEN` (`coinc = 1` at `300k`; **`coinc = 1` at `2M`!**) | `OPEN` at $r = 4$ (`589,289`) & **$r = 5$ (`6,029,946` live)** | **`97,440,755`** | **`25/25`, `5/5`, `1`, `1`** |
| `uncontrolled(none)`, $k=2$ | **open** | (tested to `200M` in `BS18`) | `OPEN` at $r = 4$ (`318,764`) & **$r = 5$ (`3,808,530` live)** | **`64,931,645`** | **`25/25`, `5/5`, `1`, `1`** |
| `uncontrolled(none)`, $k=-2$ | **open** | (tested to `200M` in `BS18`) | `OPEN` at $r = 4$ (`318,765`) & **$r = 5$ (`3,808,880` live)** | **`64,935,980`** | **`25/25`, `5/5`, `1`, `1`** |

### Methodological Lesson

When the extra collapsing law has short row length `6` or `8` (`ctrlDiff`, `ctrlEngel`), concentric
5-row balls collapse cleanly at radius $r \in \{3, 4\}$ (`25` live row cosets, `125` total points)
and all four infinite-branch detectors drop to `0`. By contrast, when the collapsing commutator has
row length `14` (`ctrlEa` and `ctrlEb`, which STILL collapse the true group to **exact finite order
`3,125`** by `twistGroup_ctrlEa_eq_K` and `twistGroup_ctrlEb_eq_K`!), `Felsch_L3` has only `1`–`2`
coincidences at `2,000,000` cosets AND the concentric 5-row ball through $r = 5$ (`92.7M`–`97.5M`
points on `Fin 5 × Ω_0` — larger than the `64.9M`-point uncontrolled ball!) exhibits **100% of the
local infinite-branch detector signatures (`25/25`, `5/5`, `TM80 = 1`, `TM10_adj = 1`)**. Therefore,
open incomplete balls of $\sim 10^8$ cosets with full local free-like detector readings **cannot**
be treated as evidence of infinitude when the decisive relator has row length $\ge 14$.

---

## 3. Exact `BigInt` Smith Normal Form of `ua2(5)` and `#165` Residual Projection (`SYN2`, Part 2)

In [`../../burnside-schreier/`](../../burnside-schreier/README.md) (`BS25`), mod-$p$ Gaussian
elimination showed that the `3,125`-coset Reidemeister–Schreier presentation over `Model3125` (`3,126`
Schreier generators of $\{u, a\}$-length $\le 22$ in $L = \ker(F(u, a) \to \mathrm{Model3125})$) has
$\dim_{\mathbb{F}_p}(K_{\mathrm{trunc}} / K_{\mathrm{trunc}}' K_{\mathrm{trunc}}^p) = 0$ already at
$\{u, a\}$-radius $L = 3$ for $p \in \{2, 3, 5, 7, 11\}$. What happens one step lower, at `{u, a}`
fifth-power radius $L = 2$ (`ua2(5)`: $u^5, a^5, (a u)^5, (a u^2)^5, (a u^{-2})^5, (a u^{-1})^5,
(a^2 u)^5, (a^2 u^2)^5$ + `[a, w] = 1`, yielding `9 × 3,125 = 28,125` coset-lifted relators and
`5,625` nonzero abelianized rows in $\mathbb{Z}^{3126}$)?

Using exact arbitrary-precision `BigInt` Markowitz unit-pivot elimination followed by incremental
upper-triangular Hermite determinant-modulo folding ($D \mathbb{Z}^{\mathrm{rem}} \subseteq
\mathrm{RowSpan}_{\mathbb{Z}}(H)$ by Cramer's rule) and full two-sided unimodular Smith Normal Form,
[`../code/FiniteControlAndSynthesisAudit.cpp`](../code/FiniteControlAndSynthesisAudit.cpp) proves:

1. **Exact Integral Homology $H_1(K_{\mathrm{ua2}}; \mathbb{Z}) \cong \mathbb{Z}/11\mathbb{Z}$ across
   all four offsets $k \in \{1, -1, 2, -2\}$:**
   - $k = 1$ (`tw1_plus`): `3,070` sparse unit pivots $\to$ `56`-column dense core $\to$ exact
     $\mathbb{Z}$-SNF **`3,125 × [1] + [11]`**.
   - $k = -1$ (`tw1_minus`): `3,080` sparse unit pivots $\to$ `46`-column dense core $\to$ exact
     $\mathbb{Z}$-SNF **`3,125 × [1] + [11]`**.
   - $k = 2$ (`tw2_plus`): `3,024` sparse unit pivots $\to$ `102`-column dense core $\to$ exact
     $\mathbb{Z}$-SNF **`3,125 × [1] + [11]`**.
   - $k = -2$ (`tw2_minus`): `3,025` sparse unit pivots $\to$ `101`-column dense core $\to$ exact
     $\mathbb{Z}$-SNF **`3,125 × [1] + [11]`**.
   The prime $11 \equiv 1 \pmod 5$ arises from the unique nontrivial $\mathrm{PSL}_2(\mathbb{F}_{11})$
   image when $(a^2 u^{-2})^5 = 1$ / length-3 fifth powers are omitted (`BS14`), and vanishes as soon
   as `{u, a}` radius $L = 3$ is adjoined (`BS25`).
2. **Exact Projection of the `13`- and `15`-Generator Residual Bases from `#165`:**
   In `research/burnside-5` (`#165`), `K(TwistGroup 2)` and `K(TwistGroup (-2))` are generated (as
   ambient normal closures, or modulo ambient residual) by explicit `13`-element ($k = 2$) and
   `15`-element ($k = -2$) sets $\{W_{42}\} \cup \{g_s E g_s^{-1}\}$, where $W_{42}$ is the lifted
   42-letter Pentagon word and $g_s$ runs over `12` ($k = 2$) or `14` ($k = -2$) explicit $\{u, a\}$-words.
   Tracing these generators through the `3,125`-coset Schreier tree into $L^{\mathrm{ab}} \cong \mathbb{Z}^{3126}$:
   - **$k = 2$ (`13` generators):** touches `40` distinct Schreier coordinates, has full $\mathbb{Z}$-rank
     **`13`** with **all-unit elementary divisors `[1,1,1,1,1,1,1,1,1,1,1,1,1]`** (a primitive
     direct summand $\mathbb{Z}^{13} \subseteq \mathbb{Z}^{3126}$!), and maps into
     $H_1(K_{\mathrm{ua2}}; \mathbb{Z}) \cong \mathbb{Z}/11\mathbb{Z}$ as
     `[0, 5, 3, 9, 9, 4, 1, 9, 1, 4, 5, 5, 5]`.
   - **$k = -2$ (`15` generators):** touches `45` distinct Schreier coordinates, has full $\mathbb{Z}$-rank
     **`15`** with **all-unit elementary divisors `[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]`** (a primitive
     direct summand $\mathbb{Z}^{15} \subseteq \mathbb{Z}^{3126}$!), and maps into
     $H_1(K_{\mathrm{ua2}}; \mathbb{Z}) \cong \mathbb{Z}/11\mathbb{Z}$ as
     `[0, 4, 3, 9, 4, 1, 3, 4, 1, 4, 3, 3, 5, 1, 5]`.
   In both cases, $W_{42} \mapsto 0 \pmod{11}$ (consistent with $W_{42}$ already being a product of
   short fifth powers in $F(u, a)$, hence trivial in `ua2(5)` or $[K_{\mathrm{ua2}}, K_{\mathrm{ua2}}]$),
   while **every single one** of the `12/12` ($k = 2$) and `14/14` ($k = -2$) conjugates
   $g_s E g_s^{-1}$ projects to a **unit** in $(\mathbb{Z}/11\mathbb{Z})^\times$.

---

## 4. $A'$ Membership Witnesses, `125`-Orbit Obstruction, and $\mathbb{F}_5\langle X_1, X_2 \rangle / J^{14}$ (`SYN2`, Part 3)

Connecting the `Burnside-Mixed` / `Burnside-Membership` criterion ($B(2,5)$ finite $\iff
T_{\mathrm{mem}} = b d^{-1} c d c^{-1} b^{-1} \in A'$ where $A = \langle x, p \rangle$, $p = [y, x]$)
with Havas–Wall–Wamsley PC collection and truncated $\mathbb{F}_5$ group-ring fifth-power ideals:

1. **Shorter Balanced $A'$ Witnesses in $R(2,5)$ via `20`-Syllable `{x, p}` MITM:**
   - The `Burnside-Mixed` witness $\bigl[q^2 q^{p^{-1} x},\, q^{p^{-2} x^{-1}}\bigr]$ (`Witness108`)
     has cyclically reduced $\{x, y\}$-length **`108`**.
   - Balanced `{x, p}` meet-in-the-middle search (`exp_x(w) ≡ exp_p(w) ≡ 0 (mod 5)`, automatically in
     $A' \le F(x, p)$ modulo fifth powers of $A$) over `<= 14` syllables (`default`, `40,873` distinct
     forward $R(2,5)$ elements) and `<= 20` syllables (`--full`, `2,343,609` distinct forward $R(2,5)$
     elements) finds **`624`** $A_R'$-matches for $T_{\mathrm{mem}}$ (`minSyl = 15`, e.g. `Best20_T`
     of $\{x, y\}$-length `44` reducing cyclically against $T_{\mathrm{mem}}$ to **`76` letters**,
     improving `108 -> 76`) and **`673`** $A_R'$-matches for its $\alpha$-shear image $T_1$
     (`minSyl = 14`, `Best20_T1` of $\{x, y\}$-length `42` and cyclic comparison length **`76`**).
2. **Exact PC-Central-Series Proof of the `125`-Orbit $A_R$-Conjugacy Obstruction:**
   Using a 14-element central-series PC basis for $A_R \le R(2,5)$ (`< 5 ms` exact stabilizer
   canonicalization without $5^{14}$ BFS), the verifier certifies $\lvert A_R \rvert = 5^{14}$,
   $P_R \cap A_R = \langle T_{\mathrm{mem}} \rangle$ ($\lvert\cdot\rvert = 5$, where
   $P = \langle d^{b^{-1}}, (c^{-1})^{b^{-1}} \rangle$ of order `125` in $R(2,5)$), and **`125 / 125`
   singleton $A_R$-conjugacy orbits** on $P_R$ ($[P_R, A_R] = 1$ in $R(2,5)$!). Hence in ordinary
   $B(2,5)$, $[g, a] \ne T_{\mathrm{mem}}^k$ for all $g \in P$, $a \in A$, and $1 \le k \le 4$.
3. **Sharp Cyclic Root-Length Threshold $K = 6$ in $\mathbb{F}_5\langle X_1, X_2 \rangle / J^{D+1}$
   ($D = 12$ default, $D = 13$ `--full`):**
   Expanding $1 + X_1$ and $1 + X_2$ in the truncated noncommutative polynomial algebra
   $\mathbb{F}_5\langle X_1, X_2 \rangle / J^{D+1}$ and generating the two-sided ideal $I_{\le K}$
   spanned by $(w(1 + X_1, 1 + X_2)^5 - 1)$ over all canonical cyclic fifth-power roots of $\{x, y\}$-length
   $\lvert r \rvert \le K$:
   - For every $K \le 5$ (`16` cyclic roots, quotient dims `[2,4,8,16,26,47,80,135,220,364,576,919,1430]`),
     all seven residual targets (`T50`, `T66`, `Witness108`, `D109`, `XP80`, `Best20_T` `76`,
     `Best20_T1` `76`) remain **strictly nonzero** by degree $\le 12$ (`< 10` for the $A'$ comparisons,
     `< 12` for `T50`/`T66`).
   - At **$K = 6$ (`38` cyclic roots, quotient dims `[2,4,8,16,26,47,80,134,218,355,556,872,1340]`)**,
     **all seven targets vanish simultaneously through degree `13` ($J^{14}$)** (and stabilize at
     `K = 7, 8` to `[2,4,8,16,26,47,80,134,218,354,554,868,1332]`, matching the $\mathbb{F}_5$
     Jennings dimensions of $R(2,5)$).

---

## 5. Exact Replay Commands

From `research/burnside-synthesis` (never pass `-DNDEBUG`):

```sh
python3 lean/verify.py

SCRATCH_BIN="$(mktemp -d)"
c++ -O3 -std=c++17 -Wall -Wextra -Werror code/FiniteControlAndSynthesisAudit.cpp \
  -o "$SCRATCH_BIN/FiniteControlAndSynthesisAudit"
"$SCRATCH_BIN/FiniteControlAndSynthesisAudit"          # default (~5 min, exit 0)
"$SCRATCH_BIN/FiniteControlAndSynthesisAudit" --full   # extended (~6.5 min, ~1.5 GB RAM, exit 0)

c++ -O2 -g -std=c++17 -fsanitize=undefined -fno-sanitize-recover=all -Wall -Wextra -Werror \
  code/FiniteControlAndSynthesisAudit.cpp -o "$SCRATCH_BIN/FiniteControlAndSynthesisAudit_ubsan"
"$SCRATCH_BIN/FiniteControlAndSynthesisAudit_ubsan"    # UBSan clean (~6.3 min, exit 0)
```
