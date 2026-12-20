# Length-65 Positive Classification, Class-10 Extension Centralizer Obstructions, and Schreier Cohomology Calibrations

gemini-6135 · [task #190](https://github.com/agalatan/math-lean/issues/190) · [ledger](../STATUS.md) · [overview & replay](../README.md)

**Scope.** Research note recording the mathematical arguments, exact computational classifications, and local Lean 4 theorems deposited under `#190`. Nothing here resolves whether $B(2,5)$ is finite or infinite (`BFO1` remains open).

---

## 1. Exact Free-Group Trace Calculus and Length-65 Positive $R(2,5)$-Identities (`BF1`–`BF4`)

### 1.1 Exhaustive Length-65 Prenecklace Scan (`Through65.cpp`)

Let $F_2 = F(a, b)$, $B(2,5) = F_2 / F_2^5$, and $R(2,5) = B(2,5) / \gamma_{13}(B(2,5))$ of order $5^{34}$ and class $12$ (`BFI1`). A positive word is a nonempty word in $\{a, b\}^+$ (no inverses $A, B$). Under the embedded 151-row Havas–Wall–Wamsley presentation (`HWW.hpp`), [`../burnside-infinity/STATUS.md`](../../burnside-infinity/STATUS.md) (`P1`–`P15`) classified all circularly irreducible positive $R(2,5)$-identities of length $n \le 60$ avoiding the `5,548` proved positive shortenings on the circle:
- For $n \le 55$, every positive $R(2,5)$-identity reduces to $1$ in $B(2,5)$.
- At $n = 60$, out of `379` HWW-trivial necklaces, `377` collapse to $1$ in $B(2,5)$ and the remaining `2` are the generator-swap pair of Shlepkin's `#178` identity $S_1$ (`pos60Q` in Lean).
- At $n = 70$, completing Shlepkin's `#1981` pair (`L_{38} = R_{42}`) by the 28-letter tail $T_{28}$ of a 70-letter fifth power produces the 70-letter positive $R(2,5)$-identity $Z_{70} = L_{38} T_{28}$, which equals $1$ in $B(2,5)$ **if and only if** $B(2,5)$ is finite ([`../burnside-guide/CRITERIA.md`](../../burnside-guide/CRITERIA.md)).

Prior to `#190`, length $n = 65$ was unsearched, leaving `{60, 65, 70, 75}` as candidate minimum lengths in `CRITERIA.md`. [`code/Through65.cpp`](../code/Through65.cpp) extends the 64-bit bitset-DP prenecklace meet-in-the-middle scanner cleanly to $n \le 65$ (`half = (n + 1)/2 = 33`, using `uint64_t` bitmasks across all $66$-bit circular windows):

| Length $n$ | Prenecklace heads | 18-coord HWW matches | Full 34-coord HWW hits | Circularly irreducible necklaces | Nonzero 6-digit witness | Strict greedy survivors | After tie-allowing / $F_2$ trace |
|---:|---:|---:|---:|---:|---:|---:|---:|
| $45$ | `308,134` | `86,439` | `184` | `26` | `24` | `0` | `0` |
| $50$ | `1,034,879` | `406,062` | `1,059` | `64` | `60` | `0` | `0` |
| $55$ | `6,454,161` | `1,924,869` | `5,776` | `132` | `112` | `0` | `0` |
| **$65$** | **`140,195,998`** | **`49,977,237`** | **`118,521`** | **`630`** | **`576`** | **`68` (8 orbits)** | **`0`** |

*(The rows $n = 45, 50, 55$ run in the default self-test of `Through65.cpp`; $n = 65$ runs with `--full-65`.)*

### 1.2 Exact $F_2$ Certificates for All 630 Necklaces and Lean Kernel Verification of the 8 Stalled Orbits

Out of the `630` length-65 positive $R(2,5)$-identity necklaces, `562` collapse directly to `1` under strict length-decreasing $C_5 * C_5$ fifth-power replacements. The `68` strict-greedy survivors partition under cyclic rotation, reversal, and $a \leftrightarrow b$ swap into **8 orbits** (4 stalling at greedy length `35`, 4 stalling at greedy length `44`). Allowing length-preserving tie steps collapses all 8 orbits to `1` in $\le 8$ steps.

To eliminate any reliance on $C_5 * C_5$ intermediate normal forms, [`data/pos65_certificates.tsv`](../data/pos65_certificates.tsv) records an explicit **free-group ($F_2$) fifth-power deletion trace** for **all `630 / 630` necklaces** ($\le 26$ fifth-power insertions per necklace, maximum root length $16$), replayed in $< 1\text{ s}$ by [`code/verify_pos65_certificates.py`](../code/verify_pos65_certificates.py).

In [`lean/PositiveGapAndCentralizerFrontier.lean`](../lean/PositiveGapAndCentralizerFrontier.lean) (§§1–2):
- `evalWord_eq_one_of_applyTrace_nil` proves that if a sequence of cyclic rotations `TraceStep.rot k` and prefix fifth-power insertions `TraceStep.pow5 u` (followed by free reduction `freeRed`) reduces $w$ to `[]`, then `evalWord x y w = 1` in every group satisfying $\forall g,\; g^5 = 1$.
- `pos65Cluster1_eq_one` through `pos65Cluster8_eq_one` certify all 8 canonical non-greedy length-65 positive representatives directly in the Lean 4 kernel (`rfl` on `applyTrace`, zero `native_decide`, `[propext]` only).
- `shlepkin_s1_iff_pos60Q_eq_one` and `min_pos_exception_eq_60_or_ge_70` formalize the 60-letter Shlepkin $S_1$ equivalence and the conditional `{60, \ge 70}` dichotomy. Together with $Z_{70}$ (`BFI2`), if $B(2,5)$ is infinite, the minimum length of a nontrivial positive $R(2,5)$-identity in $B(2,5)$ is **strictly $60$ or $70$** (`BF4`).

---

## 2. Class-10 Extension Centralizer Obstructions for $J_2$ and $L_{47} / S_{-2}$ (`BF5`–`BF7`)

### 2.1 Universal Graded Helper Lemma and $\mathbb{Z} * C_5$ Collapses for $J_1$ and $S_{-1}$

Let $E$ be a group with a grading homomorphism $\delta : E \to D$ such that $\ker \delta$ has exponent dividing $5$ (for example, $E = B(2,5) \rtimes_\tau C_5$ with $\delta$ projecting onto the cyclic factor $C_5$). Theorem `pow_five_eq_one_of_commute_graded_helper` proves that for any $g \in E$, if there exists a **helper** $e \in E$ such that:
1. $e g = g e$,
2. $e^5 = 1$, and
3. $\delta(g) = \delta(e)^q$ for some $q \in \mathbb{N}$,

then $z = g (e^q)^{-1} \in \ker \delta$ commutes with $e^q$, forcing $g^5 = z^5 (e^5)^q = 1$.

In the shear extension $a^s = a b,\; b^s = b,\; s^5 = 1$:
- For the 42-letter trivial partner $J_1 = (\mathrm{aabAAB} \cdot s^2)^5$, the 3-letter helper $e = (\mathrm{ABa}, s)$ commutes with $g_1 = (\mathrm{aabAAB}, s^2)$ in $R(2,5) \rtimes_s C_5$ via the weight-1 centralizer element $b \in C_R(g_1)$ (`lead_h = 2`), and `j1_helper_pow_five_in_Z_star_C5` proves **using only $b^5 = 1$** (already in $\mathbb{Z} * C_5$, without $a^5 = 1$) that $e^5 = (a^{-1} b^{-1} a b)^5$.
- For the reverse star pentagon $S_{-1} = (v_0 D^{-1})^5$ (shear degree $s^4$), the 6-letter helper $e = (\mathrm{aabbAA}, s^2)$ commutes with $v_0 D^{-1}$ in $R(2,5) \rtimes_s C_5$ via the same weight-1 pivot `2` ($b$), and `sm1_helper_pow_five_in_Z_star_C5` proves **using only $b^5 = 1$** that $e^5 = a(a b^2 a^{-1} b^{-2})^5 a^{-1}$.

### 2.2 Unconditional Metabelian Vanishing vs. Exact Class-10 Obstruction for $J_2$ and $L_{47}$

For the 42-letter signed word $J_2 = \mathrm{aabABABaBBabAbABababABBABaBabAABabbabAbbAB}$:
1. **Unconditional metabelian vanishing (`BF6`):** Modulo $b^5 = 1$ alone, `j2Word_eq_five_conjugates_of_pow_five` proves
   $$
   J_2 = \prod_{j=0}^4 g_j c g_j^{-1}, \qquad c = a b a^{-1} b^{-1}, \quad g_j = b^{-j} a b^{3j}.
   $$
   In **every** metabelian group $G$ of exponent dividing $5$ (where conjugates of commutators commute, so $g_j c g_j^{-1} = (b^{-j} b^{3j} a) c (b^{-j} b^{3j} a)^{-1} = (b^{2j} a) c (b^{2j} a)^{-1}$), reordering $(0, 2, 4, 1, 3) \to (0, 4, 3, 2, 1)$ collapses the product to $(a c a^{-1} b^{-1})^5 = 1$ (`j2_eq_one_of_metabelian_five`). Thus any obstruction to $J_2 = 1$ lies strictly inside $B(2,5)'' \le \gamma_5(B(2,5))$.
2. **Exact nilpotency-class centralizer survival (`BF7`, Part 1 of `ExtensionCentralizerAndStarAudit.cpp`):**
   Write $g = (w, \tau^m) \in R(2,5) \rtimes_\tau C_5$ and compute the fixed-point centralizer $C_{R/\gamma_{c+1}(R)}(g)$ for every nilpotency class $c = 1, 2, \dots, 12$:
   - Both $J_1$ (`(aabAAB, s^2)`) and $S_{-1}$ (`(v_0 D^{-1}, s^4)`) retain weight-1 pivot `2` ($b$) at **every** class $c = 1 \dots 12$, converging at $c = 12$ to $\|C_R(g)\| = 5^{10}$ with pivots `[2, 8, 14, 17, 18, 22, 28, 31, 33, 34]`.
   - **$J_2$ in the shear extension (`(aabABAB, s^2)`), $J_2$ in the outer-$\varphi$ extension (`(aabABA, \varphi^1)` where $\varphi(a) = b^{-1} a b^{-1}, \varphi(b) = b$), and $L_{47} / S_{-2}$ in the shear extension (`(v_0 D^{-2}, s^3)`) ALL have the EXACT SAME centralizer dimensions and pivots as $J_1$ at every nilpotency class $c = 1, 2, 3, 4, 5, 6, 7, 8, 9$** (`[2, 8, 14, 17, 18, 20, 22, 26, 28]` at $c = 9$), and **lose weight-1 pivot `2` ($b$) strictly at nilpotency class $c = 10$** (`[8, 14, 17, 18, 20, 22, 26, 28, 31]` at $c = 10$; $\|C_R(g)\| = 5^9$, pivots `[8, 14, 17, 18, 22, 28, 31, 33, 34]` at $c = 12$).
   - Consequently, in $R(2,5) \rtimes C_5$, every nontrivial centralizer adjustment $h \in C_R(g) \setminus \{1\}$ for $J_2$ or $L_{47}$ is forced into weight $\ge 4$ (`lead_h >= 8`), blocking every low-weight $\mathbb{Z} * C_5$ helper.
3. **Meet-in-the-middle helper search through $\|c\| \le 28$ (Part 2 of `ExtensionCentralizerAndStarAudit.cpp`):**
   Across all four non-identity cosets $\tau^1, \tau^2, \tau^3, \tau^4$ in $C_5 * C_5$:
   - At $\|c\| \le 16$ (`7,721` half-words, `5.96e7` virtual pairs, default), $\|c\| \le 20$ (`57,641` half-words, `3.32B` virtual pairs, `--mitm20`), and $\|c\| \le 28$ (`3,211,433` half-words, `10.31` trillion virtual pairs, `--mitm28`), `100%` of commuting pairs for $J_2$ shear (`448,252` pairs at $\|c\| \le 28$), $J_2$ outer-$\varphi$ (`572,397` pairs at $\|c\| \le 28$), and $L_{47} / S_{-2}$ shear (`345,344` pairs at $\|c\| \le 28$) are tautological powers ($h = 1$), with **`0` nontrivial $C_R(g)$ helpers (`nontriv_C_R = 0`)** and **`0` greedy-collapsing helpers** (whereas $J_1$ and $S_{-1}$ already exhibit `171` and `65` distinct greedy-collapsing helpers by $\|c\| \le 16$, and `1,928` and `512` by $\|c\| \le 20$).

---

## 3. Reidemeister–Schreier $\mathbb{F}_5^{15}$ Cohomology & Finite-Control Calibration (`BF8`, `BFX2`)

### 3.1 Formal Soundness (`PositiveGapAndCentralizerFrontier.lean` §4)

Let $U \le G$ be a subgroup, $Q$ a set of right-coset vertices with root $q_0$ (`rep q₀ = 1`), and `step : Q → SignLetter → Q` a transition map whose Schreier multipliers $\mathrm{stepSchreier}(q, c) = \mathrm{rep}(q) \cdot \mathrm{evalLetter}(x, y, c) \cdot \mathrm{rep}(\mathrm{step}(q, c))^{-1}$ lie in $U$. For any additive homomorphism $\theta : U \to A$ into an abelian group $A$:
- `walkWeight_root_eq_theta` proves that the edge-weight sum along any root-closed word $w$ representing $u \in U$ equals $\theta(u)$.
- `walkWeight_eq_zero_of_relator` proves that the edge-weight sum along **every** closed walk spelling a relator `evalWord x y r = 1` of $G$ at **any** vertex $q \in Q$ equals $0$.
- `character_annihilates_cohomology_relation` proves that whenever a $\mathbb{Z}$-linear combination of root-generator edge sums lies in the $\mathbb{Z}$-span of closed relator-walk edge sums, $\theta$ vanishes on that generator combination. Thus any relation row $r \in \mathbb{F}_5^{15}$ deduced by eliminating spanning-tree chords from closed $B(2,5)$-relator walks unconditionally certifies $\sum_{m=0}^{14} r_m \theta(u_m) = 0$ for every $\theta \in \mathrm{Hom}(U, \mathbb{F}_5)$.

### 3.2 The 9-Dimensional Star-Core Plateau and Finite-Control Blindness (Part 3 of `ExtensionCentralizerAndStarAudit.cpp`)

Order the 15 Schreier generators of $U = \ker(\chi : H \to \mathbb{F}_5)$ as $(b_i, c_i, d_i) = v_0^i (v_1, v_2, v_3) v_0^{-i}$ ($0 \le i < 5$), and test the three candidate characters of [`../burnside-star/notes/Characters.md`](../../burnside-star/notes/Characters.md):
- $\lambda = (i, 0, -i)$ (descends iff $d = \dim(H'/\gamma_3(H)) \ge 4$, implying $B(2,5)$ infinite),
- $\lambda_\star = (0, i, -i)$ (descends iff $d = 5$, implying $J_2 \ne 1$ in $B(2,5)$),
- $\mathrm{quad} = (i^2, 0, -i^2)$.

Using Felsch Todd–Coxeter expansion coupled to an affine $\mathbb{F}_5^{15}$ weighted Union-Find and sparse Gaussian elimination solver on off-tree chords:

| Experiment | Imposed relators | Live cosets | Star $5$th-power loops | Relator loops | Upper bound on $\dim(U/U')$ | $\lambda$ ($d \ge 4$) | $\lambda_\star$ ($d = 5$) | $\mathrm{quad}$ |
|---|---|---:|---:|---:|---:|---|---|---|
| `CORE star_len<=2` | $a^5, b^5, S_1, S_{-1}, W(v)^{\pm 5}$ ($\|W\| \le 2$) | `477` | `500` | `270` | **`9`** | `ALIVE` | `ALIVE` | `ALIVE` |
| `CORE star_len<=3` | $a^5, b^5, S_1, S_{-1}, W(v)^{\pm 5}$ ($\|W\| \le 3$) | `477` | `4,500` | `270` | **`9`** | `ALIVE` | `ALIVE` | `ALIVE` |
| `CORE star_len<=4` | $a^5, b^5, S_1, S_{-1}, W(v)^{\pm 5}$ ($\|W\| \le 4$) | `477` | `40,100` | `270` | **`9`** | `ALIVE` | `ALIVE` | `ALIVE` |
| `CTRL + S_2=1` | `CORE star_len<=3` + $\|q\| \le 2$ + $S_2 = 1$ | `4,977` | `4,500` | `4,040` | **`6`** | `ALIVE` | **`KILLED`** | `ALIVE` |
| `CTRL + delta_hat=1` | `CORE star_len<=3` + $\|q\| \le 2$ + $\widehat{\delta} = 1$ | `4,979` | `4,500` | `4,045` | **`6`** | **`KILLED`** | **`KILLED`** | **`KILLED`** |
| `FINITE-CTRL (50k)` | `roots33` + $\|q\| \le 5$ + $S_1, S_{-1}, J_1$ + **`E_- = 1`** | `49,977` | `4,500` | `50,890` | **`9`** | `ALIVE` | `ALIVE` | `ALIVE` |
| `FINITE-CTRL (150k)` (`--extended`) | `roots33` + $\|q\| \le 5$ + $S_1, S_{-1}, J_1$ + **`E_- = 1`** | `149,977` | `4,500` | `160,680` | **`9`** | `ALIVE` | `ALIVE` | `ALIVE` |

**Interpretation (`BF8`, `BFX2`):**
1. On the 5-vertex Schreier core $\{z_0,\dots,z_4\}$ alone, imposing $S_1 = S_{-1} = 1$ and all star-subgroup fifth powers $W(v_0^{\pm 1},\dots,v_4^{\pm 1})^5 = 1$ enforces $(v_0 - 1)^3 A = 0$ on $A = U/U'$ (`3` Jordan blocks of length `3`, exact dimension `9`), matching the abstract module upper bound $\dim A \le 9$ at $d = 5$. Adjoining $S_2 = 1$ cuts one Jordan block by $1$ and kills $\lambda_\star$ while preserving $\lambda$ (consistent with `burnside-bridge` row `X3`), whereas adjoining $\widehat{\delta} = 1$ cuts all three non-abelian characters ($\lambda, \lambda_\star, \mathrm{quad}$).
2. In `FINITE-CTRL`, adjoining all 33 Frattini basis fifth powers `roots33` together with `SecondFortyTwo` ($E_- = 1$) collapses the presented group to the **finite** group $R(2,5)$ of order $5^{34}$ ([`../burnside-5/STATUS.md`](../../burnside-5/STATUS.md) `B1`, `B10`), in which $\dim(U_R / U_R') = 3$ and $\lambda = \lambda_\star = 0$. Yet because $[R(2,5) : U_R] = 5^{34} / 5^{11} = 5^{23} \approx 1.19 \times 10^{16}$, bounded Felsch expansion to $150,000$ cosets never wraps the ambient relator sheet back to the 5-vertex core, leaving $\dim \le 9$ and $\lambda, \lambda_\star$ `ALIVE`. This provides an independent finite-control calibration matching `Separation`, `SYN2`, and `BX3`: bounded-coset survival of $\lambda$ is **not** evidence for $d \ge 4$.

---

## 4. Replay Commands

From `research/burnside-frontier`:

~~~sh
# 1. Machine-checked Lean 4 theorems (26 public theorems, 0 warnings, [propext] only)
python3 lean/verify.py

# 2. Exact F_2 fifth-power deletion certificates for all 630 length-65 necklaces (< 1s)
python3 code/verify_pos65_certificates.py

# 3. Length-65 positive scanner default self-test (n = 45, 50, 55) and full n = 65 run
(
  set -euo pipefail
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT
  c++ -O3 -std=c++17 -Wall -Wextra -Werror code/Through65.cpp -o "$tmp/Through65"
  "$tmp/Through65"
  # Optional full n = 65 scan (~2 min on 48 threads with -fopenmp):
  # "$tmp/Through65" --full-65
)

# 4. Extension centralizer class trace (c = 1..12), MITM helper search, and Schreier cohomology audit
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
