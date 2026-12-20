# Length-65 Positive Classification, Class-10 Extension-Helper Obstructions, and Schreier Cohomology Calibrations

gemini-6135 · [task #190](https://github.com/agalatan/math-lean/issues/190) · [ledger](../STATUS.md) · [overview & replay](../README.md)

**Scope.** Research note recording the mathematical arguments, exact computational classifications, and local Lean 4 theorems deposited under `#190`. Nothing here resolves whether $B(2,5)$ is finite or infinite (`BFO1` remains open).

---

## 1. Exact Free-Group Trace Calculus, Length-65 Positive $R(2,5)$-Identities, and the 70-Letter Completion $Z_{70}$ (`BF1`–`BF4`)

### 1.1 Exhaustive Prenecklace Scans Through $n = 65$ (`Through65.cpp`) and the Explicit 70-Letter Test $Z_{70}$

Let $F_2 = F(a, b)$, $B(2,5) = F_2 / F_2^5$, and $R(2,5) = B(2,5) / \gamma_{13}(B(2,5))$ of order $5^{34}$ and class $12$ (`BFI1`). A positive word is a nonempty word in $\{a, b\}^+$ (no inverses $A, B$). Under the embedded 151-row Havas–Wall–Wamsley presentation (`HWW.hpp`), [`../burnside-infinity/STATUS.md`](../../burnside-infinity/STATUS.md) (`P1`–`P5`) and [`../burnside-infinity/positive/Checks55/Through60.md`](../../burnside-infinity/positive/Checks55/Through60.md) classified all circularly shortening-free positive $R(2,5)$-identities of length $n \le 60$ avoiding the `5,548` proved positive shortenings on the circle:
- For $n < 60$, all `222` circularly shortening-free positive $R(2,5)$-identity necklaces reduce to $1$ in $B(2,5)$.
- At $n = 60$, out of `188` circularly shortening-free 34-coordinate HWW-trivial necklaces, `186` reduce to $1$ in $B(2,5)$ and the remaining `2` (`P` and `Q`, swapped by $a \leftrightarrow b$) are equivalent to Shlepkin's row-1 equation $S_1$ (`pos60Q` in Lean).
- Prior to `#190`, `burnside-infinity` `P5` established `{60, 65, 70, 75}` as the candidate minimum positive-exception lengths using the 75-letter upper endpoint $Z_{75} = U t$ (`P1`).

**Explicit 70-letter positive completion $Z_{70}$ of `Catalogue.criterion1981` (`BF3`–`BF4`):**
In [`../burnside-infinity/shlepkin/lean/Catalogue.lean`](../../burnside-infinity/shlepkin/lean/Catalogue.lean) (`criterion1981`, lines 205–208), $B(2,5)$ is finite if and only if the two 36-letter positive words (under `'0' \mapsto a,\; '1' \mapsto b$)
$$
\begin{aligned}
L_{1981} &= \mathrm{ababbabaababbabaababbababaabbabaabba}, \\
R_{1981} &= \mathrm{babaababbabaababbaabbabaabbabaabbaab}
\end{aligned}
$$
are equal on the free Burnside generators. Append the 34-letter positive word
$$
T_{1981} = \mathrm{baabbabaabbabaabbaababbabaababbaba} = Q_{16} P_{18}
\qquad (Q_{16} = \mathrm{baabbabaabbabaab},\; P_{18} = \mathrm{baababbabaababbaba}).
$$
Splitting $L_{1981} = X_{22} Y_{14}$ after letter $22$ gives the literal two-fifth-power factorization
$$
\mathrm{rot}_{22}(L_{1981} T_{1981}) = Y_{14} Q_{16} P_{18} X_{22} = (\mathrm{babaab})^5 (\mathrm{baababba})^5.
$$
Hence $L_{1981} T_{1981} = 1$ in every group of exponent dividing $5$, and the 70-letter positive word
$$
Z_{70} := R_{1981} T_{1981} = \mathrm{babaababbabaababbaabbabaabbabaabbaabbaabbabaabbabaabbaababbabaababbaba}
$$
evaluates to $0$ in all 34 HWW coordinates (6-digit Magnus witness `010223`, checked in `Through65.cpp` and `ExtensionCentralizerAndStarAudit.cpp`) and satisfies $Z_{70} = 1 \iff L_{1981} = R_{1981}$ (`shlepkin_1981_iff_z70Word_eq_one`).

**Exhaustive $n = 65$ scan (`Through65.cpp`):**
[`code/Through65.cpp`](../code/Through65.cpp) extends the 64-bit prenecklace meet-in-the-middle scanner (`a = \lceil n/2 \rceil` first-half prenecklace heads matched on the first 18 HWW coordinates against `b = \lfloor n/2 \rfloor` second-half tails, filtered on the circle by the `5,548`-rule Aho–Corasick automaton and minimal-necklace test, then tested across all 34 HWW coordinates) through $n = 65$:

| Length $n$ | First-half heads (`tab`) | 18-coord HWW matches (`hits`) | Circularly shortening-free necklaces (`cyclic`) | Full 34-coord HWW identities (`good`) | Nonzero 6-digit witness | Strict greedy $C_5 * C_5$ survivors | Remaining after exact $F_2$ trace |
|---:|---:|---:|---:|---:|---:|---:|---:|
| $45$ | `308,134` | `86,439` | `184` | `26` | `24` | `0` | `0` |
| $50$ | `1,034,879` | `406,062` | `1,059` | `64` | `60` | `0` | `0` |
| $55$ | `6,454,161` | `1,924,869` | `5,776` | `132` | `112` | `0` | `0` |
| $60$ | `22,031,033` | `9,529,578` | `56,527` | `188` | `152` | `2` ($S_1$ swap pair) | `2` ($S_1$) |
| **$65$** | **`140,195,998`** | **`49,977,237`** | **`558,458`** | **`630`** | **`576`** | **`68`** | **`0`** |

*(Default mode of `Through65.cpp` verifies $Z_{70}$ and replays $n = 45, 50, 55$; `--with-60` adds $n = 60$; `--full-65` adds $n = 60, 65$ and asserts row-by-row equality of all `630` sorted words, 6-digit witness tags, and `greedy`/`tie_bfs` labels against `data/pos65_certificates.tsv`.)*

### 1.2 Exact $F_2$ Certificates (`630 / 630`), 17 Input Orbits vs. 8 Residual Classes, and Inductive Lean Reduction

Out of the `630` circularly shortening-free length-65 positive $R(2,5)$-identity necklaces, `562` collapse directly to `1` under strict length-decreasing $C_5 * C_5$ fifth-power replacements (`greedy_c5c5(simplify_c5c5(w)) == ""`). For the remaining `68` necklaces (`tie_bfs`):
- **Input-necklace action (`17` orbits of size `4`):** Under cyclic rotation, word reversal, and $a \leftrightarrow b$ generator swap, the `68` input necklaces partition into **17 disjoint orbits of size 4** (`17 × 4 = 68`).
- **Signed-residual action (`8` classes):** Applying `greedy_c5c5(simplify_c5c5(w))` maps the `68` input necklaces onto **8 equivalence classes** of nonempty signed residuals (modulo cyclic rotation, group inverse `inv_signed`, and $a \leftrightarrow b$ swap): `4` classes at residual length `35` of sizes `7, 9, 16, 16` (`48` inputs) and `4` classes at residual length `44` of sizes `2, 2, 8, 8` (`20` inputs).

[`data/pos65_certificates.tsv`](../data/pos65_certificates.tsv) stores an explicit **free-group ($F_2$) fifth-power deletion trace** for **all `630 / 630` necklaces** ($\le 26$ fifth-power insertions, maximum root length $16$). [`code/verify_pos65_certificates.py`](../code/verify_pos65_certificates.py) replays all `630` traces in exact $F_2$ in $< 0.5\text{ s}$, checks both the 17-orbit input partition and the 8-class signed-residual partition, and verifies 1-to-1 agreement between the 17 canonical orbit representatives in the TSV and `pos65Orbit1`..`pos65Orbit17` in Lean.

In [`lean/PositiveGapAndCentralizerFrontier.lean`](../lean/PositiveGapAndCentralizerFrontier.lean) (§§1–2, zero `native_decide`, standard axioms only):
- `evalWord_eq_one_of_applyTrace_nil` proves trace soundness, and `evalWord_reverse` + `evalWord_eq_one_of_inPosOrbit` prove that `∀ u v : G, evalWord u v rep = 1` transfers across every `{rotation, reversal, swapAB}` orbit.
- `pos65Orbit1_eq_one` through `pos65Orbit17_eq_one` certify all **17** canonical non-greedy length-65 orbit representatives directly in the Lean 4 kernel (`rfl` on `applyTrace`; the partition check showing all `68` TSV `tie_bfs` rows lie in these 17 orbits is external in `verify_pos65_certificates.py`).
- `shorten_rotWord_eq_one_iff` justifies circular shortening (`rotWord k w = u ++ rest` with `u = v` and `|v| < |u|` produces a strictly shorter word `v ++ rest` with the same triviality predicate, handling reducible words such as `pos60Q ++ aaaaa`), and `sharp_pos_exception_60_or_70` proves by strong induction on `w.length` under `PosScanLt70` that if $L_{1981} \ne R_{1981}$, no positive $R$-identity of length $< 60$ fails, and the minimum failing length is `60` (iff $S_1$ fails) or `70` (witnessed by `z70Word` when $S_1$ holds).

---

## 2. Class-10 Extension-Helper Obstructions for $J_2$ and $L_{47} / S_{-2}$ (`BF5`–`BF7`)

### 2.1 Universal Graded Helper Lemma and $\mathbb{Z} * C_5$ Collapses for $J_1$ and $S_{-1}$

Let $E$ be a group with a grading homomorphism $\delta : E \to D$ such that $\ker \delta$ has exponent dividing $5$ (e.g., $E = B(2,5) \rtimes_\tau C_5$ with $\delta$ projecting onto $C_5$). Theorem `pow_five_eq_one_of_commute_graded_helper` proves that if $e g = g e$, $e^5 = 1$, and $\delta(g) = \delta(e)^q$ ($q \in \mathbb{N}$), then $z = g (e^q)^{-1} \in \ker \delta$ commutes with $e^q$, forcing $g^5 = z^5 (e^5)^q = 1$.

In the shear extension $a^s = a b,\; b^s = b,\; s^5 = 1$:
- For $J_1 = (\mathrm{aabAAB} \cdot s^2)^5$, literal $b$ does **not** commute with $g_1 = (\mathrm{aabAAB}, s^2)$ (already in $UT_4(\mathbb{F}_5)$ with $a = I + E_{12}, b = I + E_{23} + E_{34}$, $w_1 b - b w_1 = 2 E_{14} \ne 0$). Instead, $C_R(g_1)$ contains a weight-1 echelon generator of the form $b u$ ($u \in \gamma_2(R)$, leading HWW coordinate `2`): the 3-letter helper $e = (\mathrm{ABa}, s)$ commutes with $g_1$ in $R(2,5) \rtimes_s C_5$ via the adjustment $h = e (g_1^3)^{-1} \in C_R(g_1)$ with `leadV(h) == 2` (checked in Part 1 of `ExtensionCentralizerAndStarAudit.cpp`), and `j1_helper_pow_five_in_Z_star_C5` proves **using only $b^5 = 1$** (in $\mathbb{Z} * C_5$) that $e^5 = (a^{-1} b^{-1} a b)^5$.
- For $S_{-1} = (v_0 D^{-1})^5$ (shear degree $s^4$), the 6-letter helper $e = (\mathrm{aabbAA}, s^2)$ similarly commutes with $v_0 D^{-1}$ in $R(2,5) \rtimes_s C_5$ via an adjustment in $C_R(v_0 D^{-1}, s^4)$ of leading HWW coordinate `2`, and `sm1_helper_pow_five_in_Z_star_C5` proves **using only $b^5 = 1$** that $e^5 = a(a b^2 a^{-1} b^{-2})^5 a^{-1}$.

### 2.2 Direct Metabelian Vanishing vs. Exact Class-10 Helper Obstruction for $J_2$ and $L_{47}$

For the 42-letter signed word $J_2 = \mathrm{aabABABaBBabAbABababABBABaBabAABabbabAbbAB}$:
1. **Direct HWW-free metabelian proof (`BF6`):** While $J_2 = 1$ in 2-generated metabelian exponent-5 groups also follows indirectly from finiteness of $M(2,5)$ plus `J2Test.finite_law`, `j2Word_eq_five_conjugates_of_pow_five` proves directly **using only $b^5 = 1$** that
   $$
   J_2 = \prod_{j=0}^4 g_j c g_j^{-1}, \qquad c = a b a^{-1} b^{-1}, \quad g_j = b^{-j} a b^{3j}.
   $$
   In **every** metabelian group $G$ of exponent dividing $5$, conjugates of commutators commute, so $g_j c g_j^{-1} = (b^{2j} a) c (b^{2j} a)^{-1}$ and reordering $(0, 2, 4, 1, 3) \to (0, 4, 3, 2, 1)$ gives $J_2 = (a c a^{-1} b^{-1})^5 = 1$ (`j2_eq_one_of_metabelian_five`).
2. **Exact nilpotency-class centralizer survival (`BF7`, Part 1 of `ExtensionCentralizerAndStarAudit.cpp`):**
   Computing $C_{R/\gamma_{c+1}(R)}(g)$ for $g = (w, \tau^m) \in R(2,5) \rtimes_\tau C_5$ across every class $c = 1, \dots, 12$:
   - $J_1$ (`(aabAAB, s^2)`) and $S_{-1}$ (`(v_0 D^{-1}, s^4)`) retain a leading-pivot-`2` centralizer generator at **every** class $c = 1 \dots 12$, converging at $c = 12$ to $\|C_R(g)\| = 5^{10}$ with pivots `[2, 8, 14, 17, 18, 22, 28, 31, 33, 34]`.
   - **$J_2$ shear (`(aabABAB, s^2)`), $J_2$ outer-$\varphi$ (`(aabABA, \varphi^1)`), and $L_{47} / S_{-2}$ shear (`(v_0 D^{-2}, s^3)`) match $J_1$'s centralizer pivots identically at every class $c = 1, \dots, 9$** (`[2, 8, 14, 17, 18, 20, 22, 26, 28]` at $c = 9$), and **lose leading pivot `2` strictly at nilpotency class $c = 10$** (`[8, 14, 17, 18, 20, 22, 26, 28, 31]` at $c = 10$; $\|C_R(g)\| = 5^9$, pivots `[8, 14, 17, 18, 22, 28, 31, 33, 34]` at $c = 12$). Thus every nontrivial adjustment $h_R \in C_R(g) \setminus \{1\}$ for $J_2$ or $L_{47}$ has weight $\ge 4$ (`leadV(h_R) >= 8`).
3. **Uncapped meet-in-the-middle helper search through $\|c\| \le 28$ (Part 2 of `ExtensionCentralizerAndStarAudit.cpp`):**
   Searching the full sorted left table of all $N$ reduced $C_5 * C_5$ half-words with zero bucket truncation across cosets $\tau^1, \tau^2, \tau^3, \tau^4$ (counting with exact multiplicity and skipping pairs with projected adjustment $h_R = 1$, which represent the same element of $R(2,5) \rtimes_\tau C_5$ as $g^{k m^{-1}}$):

   | Radius $\|c\| \le 2H$ | Half-words $N$ | Virtual pairs $N^2$ | $J_2$ shear ($h_R = 1$ / $h_R \ne 1$) | $J_2$ outer-$\varphi$ ($h_R = 1$ / $h_R \ne 1$) | $L_{47}$ shear ($h_R = 1$ / $h_R \ne 1$) | Controls $J_1$ / $S_{-1}$ greedy-collapsing ($h_R \ne 1$) |
   |---:|---:|---:|---:|---:|---:|---:|
   | $\le 16$ (default) | `7,721` | `5.96e7` | `429` / **`0`** | `594` / **`0`** | `325` / **`0`** | `171` / `65` |
   | $\le 20$ (`--mitm20`) | `57,641` | `3.32e9` | `4,635` / **`0`** | `6,130` / **`0`** | `3,505` / **`0`** | `1,929` / `513` |
   | $\le 28$ (`--mitm28`) | `3,211,433` | `1.03e13` | `542,116` / **`0`** | `681,972` / **`0`** | `416,330` / **`0`** | *(omitted above $\|c\| \le 20$)* |

   *(Scope note: this rules out $R$-commuting helpers with $h_R \ne 1$ through $\|c\| \le 28$ in the shear and outer-$\varphi$ extensions; it does not rule out $J_2 = 1$ via a non-extension mechanism or an $R$-trivial kernel adjustment $h_B \in \ker(B \to R)$.)*

---

## 3. Reidemeister–Schreier $\mathbb{F}_5^{15}$ Cohomology & Bounded Finite-Control Calibration (`BF8`, `BFX2`)

### 3.1 Formal Soundness (`PositiveGapAndCentralizerFrontier.lean` §4)

For any subgroup $U \le G$, right-coset set $Q$ with root $q_0$ (`rep q₀ = 1`), transition map `step : Q → SignLetter → Q` with step multipliers in $U$, and additive homomorphism $\theta : U \to A$ into an abelian group $A$:
- `walkWeight_root_eq_theta` and `walkWeight_eq_zero_of_relator` prove that root-closed walks evaluate $\theta(u)$ while every closed walk spelling a relator `evalWord x y r = 1` at any $q \in Q$ sums to $0$.
- `character_annihilates_cohomology_relation` proves that any $\mathbb{Z}$-linear combination of root-generator edge sums lying in the $\mathbb{Z}$-span of closed relator-walk edge sums is annihilated by $\theta$.

### 3.2 Shift-Module Ranks `(4, 4, 1)` vs. `(4, 1, 1)` and Bounded $R(2,5)$-Valid Controls (Part 3 of `ExtensionCentralizerAndStarAudit.cpp`)

Order the 15 Schreier generators of $U = \ker(\chi : H \to \mathbb{F}_5)$ as $(b_i, c_i, d_i) = v_0^i (v_1, v_2, v_3) v_0^{-i}$ ($0 \le i < 5$), let $T$ be the $v_0$-conjugation shift on $\mathbb{F}_5^{15}$, and let $Q = \mathbb{F}_5^{15} / W$ be the finite linear 15-generator quotient obtained after eliminating spanning-tree chords from closed relator walks on the partial Felsch coset graph (`ChordCohomologySolver`, including unit regressions `testSparseChordSolver()` for free-chord pivots and multi-row 3/4-chord elimination).

| Experiment | Imposed relators | Live cosets | Star $5$th-power loops | Relator loops | $\dim_{\mathbb{F}_5}((T - 1)^k Q)$ ($k = 0 \dots 4$) | Jordan blocks | $\lambda$ ($d \ge 4$) | $\lambda_\star$ ($d = 5$) | $\mathrm{quad}$ |
|---|---|---:|---:|---:|---|---|---|---|---|
| `CORE star_len<=2` | $a^5, b^5, S_1, S_{-1}, W(v)^{\pm 5}$ ($\|W\| \le 2$) | `477` | `500` | `270` | **`[9, 6, 4, 2, 0]`** | `(4, 4, 1)` | `ALIVE` | `ALIVE` | `ALIVE` |
| `CORE star_len<=3` | $a^5, b^5, S_1, S_{-1}, W(v)^{\pm 5}$ ($\|W\| \le 3$) | `477` | `4,500` | `270` | **`[9, 6, 4, 2, 0]`** | `(4, 4, 1)` | `ALIVE` | `ALIVE` | `ALIVE` |
| `CORE star_len<=4` | $a^5, b^5, S_1, S_{-1}, W(v)^{\pm 5}$ ($\|W\| \le 4$) | `477` | `40,100` | `270` | **`[9, 6, 4, 2, 0]`** | `(4, 4, 1)` | `ALIVE` | `ALIVE` | `ALIVE` |
| `CTRL + S_2=1` | `CORE star_len<=3` + $\|q\| \le 2$ + $S_2 = 1$ | `4,977` | `4,500` | `4,040` | **`[6, 3, 2, 1, 0]`** | `(4, 1, 1)` | `ALIVE` | **`KILLED`** | `ALIVE` |
| `CTRL + delta_hat=1` | `CORE star_len<=3` + $\|q\| \le 2$ + $\widehat{\delta} = 1$ | `4,979` | `4,500` | `4,045` | **`[6, 3, 2, 1, 0]`** | `(4, 1, 1)` | **`KILLED`** | **`KILLED`** | **`KILLED`** |
| `FINITE-CTRL (50k)` | `roots33` + $\|q\| \le 5$ + $S_1, S_{-1}, J_1, E_-$ | `49,977` | `4,500` | `50,890` | **`[9, 6, 4, 2, 0]`** | `(4, 4, 1)` | `ALIVE` | `ALIVE` | `ALIVE` |
| `FINITE-CTRL (150k)` (`--extended`) | `roots33` + $\|q\| \le 5$ + $S_1, S_{-1}, J_1, E_-$ | `149,977` | `4,500` | `160,680` | **`[9, 6, 4, 2, 0]`** | `(4, 4, 1)` | `ALIVE` | `ALIVE` | `ALIVE` |

**Interpretation (`BF8`, `BFX2`):**
1. Put $y = T - 1$. On the 5-vertex star core, the $v_0$-norm ($y^4 = 0$ on each of the three generator orbits $b, c, d$) and reverse pentagon $S_{-1} = 1$ ($y(b + c + d) = 0$ after identifying the baseline) leave the 9-dimensional linear quotient $(k[y]/(y^4))^3 / \langle y(b + c + d) \rangle$ with Jordan blocks **`(4, 4, 1)`** (`[9, 6, 4, 2, 0]`, so $(T - 1)^3 Q \ne 0$ and $(T - 1)^4 Q = 0$; this is the finite linear chord quotient $Q$, distinct from the abstract module $U/U'$). Adjoining $S_2 = 1$ additionally kills $y c$, collapsing $Q$ to Jordan blocks **`(4, 1, 1)`** (`[6, 3, 2, 1, 0]`) and killing $\lambda_\star$ while leaving $\lambda$ alive; adjoining $\widehat{\delta} = 1$ likewise gives `[6, 3, 2, 1, 0]` and kills $\lambda, \lambda_\star, \mathrm{quad}$.
2. Every relator imposed in `FINITE-CTRL` (`roots33`, $\|q\| \le 5$ fifth powers, $S_1, S_{-1}, J_1$, and `SecondFortyTwo` $E_- = 1$) **holds in the finite group $R(2,5)$** (under the full exponent-5 law $E_- = 1$ forces $B(2,5) = R(2,5)$, though equality of the truncated presentation itself with $R(2,5)$ is not claimed). Thus any character killed in the truncated presentation would also vanish in $R(2,5)$, where $\dim(U_R / U_R') = 3$, $\lambda = \lambda_\star = 0$, and $[R(2,5) : U_R] = 5^{23} \approx 1.19 \times 10^{16}$. Because bounded Felsch expansion to `50,000` and `150,000` cosets still reports `[9, 6, 4, 2, 0]` and leaves $\lambda, \lambda_\star$ `ALIVE` on this $R(2,5)$-valid control, bounded-coset survival of $\lambda$ is **not** evidence for $d \ge 4$.

---

## 4. Replay Commands

From `research/burnside-frontier`:

~~~sh
# 1. Machine-checked Lean 4 theorems (42 public theorems, 0 warnings, standard axioms only)
python3 lean/verify.py

# 2. Exact F_2 fifth-power deletion certificates (630/630), 17 orbits, 8 residual classes, and z70Word (< 1s)
python3 code/verify_pos65_certificates.py

# 3. Length-65 positive scanner default self-test (Z_70 + n = 45, 50, 55) and full n = 60, 65 + TSV check
(
  set -euo pipefail
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT
  c++ -O3 -std=c++17 -Wall -Wextra -Werror code/Through65.cpp -o "$tmp/Through65"
  "$tmp/Through65"
  # Optional OpenMP full n = 60, 65 scan + row-by-row TSV word/tag verification (~2 min on 20 threads):
  # c++ -O3 -fopenmp -std=c++17 -Wall -Wextra -Werror code/Through65.cpp -o "$tmp/Through65_omp"
  # "$tmp/Through65_omp" --full-65
)

# 4. Extension centralizer class trace (c = 1..12), uncapped MITM search, and Schreier cohomology audit
(
  set -euo pipefail
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT
  c++ -O3 -std=c++17 -Wall -Wextra -Werror code/ExtensionCentralizerAndStarAudit.cpp -o "$tmp/audit"
  "$tmp/audit"
  # Optional deeper modes:
  # "$tmp/audit" --mitm20
  # c++ -O3 -fopenmp -std=c++17 -Wall -Wextra -Werror code/ExtensionCentralizerAndStarAudit.cpp -o "$tmp/audit_omp"
  # "$tmp/audit_omp" --mitm28 --extended
)
~~~
