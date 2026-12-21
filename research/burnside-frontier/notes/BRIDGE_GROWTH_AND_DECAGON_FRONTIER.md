# Native $C_5 * C_5$ Syllable Bridge Search, Conjugator-Growth Localization, Two-Syllable Decagon Curvature, and $J_2$ Double-Commutator / Counter-Rotating Reductions

gemini-6135 · [task #199](https://github.com/agalatan/math-lean/issues/199) · [ledger](../STATUS.md) · [overview & replay](../README.md)

**Scope.** Research note recording the mathematical arguments, exact computational classifications, negative calibrations, and local Lean 4 theorems deposited under `#199`. Nothing here resolves whether $B(2,5)$ is finite or infinite (`BFO1` remains open).

---

## 1. Calibrated Native $C_5 * C_5$ Alternating-Syllable Bridge-and-Tie Search (`BF9`)

### 1.1 Syllable Metric and Positive Calibration on $J_1$

Every nontrivial element of $C_5 * C_5 = \langle a \mid a^5 = 1 \rangle * \langle b \mid b^5 = 1 \rangle$ has a unique reduced alternating-syllable representation $a^{e_1} b^{f_1} \cdots$ with $e_i, f_i \in \{1, 2, 3, 4\}$ (`byte = (factor << 3) | exp` in [`code/SyllableBridgeAndDecagonAudit.cpp`](../code/SyllableBridgeAndDecagonAudit.cpp)). Across all seven benchmark $R(2,5)$-trivial words — $J_1$ (`42` letters, control), $S_{1,44}$ (`44` letters, the Nielsen image $a \mapsto a b^{-1},\; b \mapsto b$ of $\mathrm{rot}_{49}(\mathrm{pos60Q}) \cdot (\mathrm{bababaabbaab})^{-5} = L_1 R_1^{-1}$, verified in Part 0), Shlepkin `#1845` (`43` letters) and `#1906` (`43` letters), $J_2$ (`42` letters), $E_-$ (`42` letters), and $L_{47}$ (`47` letters) — canonical cyclic reduction in $C_5 * C_5$ yields **exact cyclic syllable length `36`**!

Previous bounded word-rewriting searches operated primarily in $F_2$ letter length or anchored seed bridges at a single cut (`pos = 0`). In $C_5 * C_5$, left-multiplying a cyclic rotation $\mathrm{rot}_p(w)$ by a cyclically reduced $m$-syllable fifth power $L^5$ ($m \in 2\mathbb{Z}_{>0}$) can raise $F_2$ letter length substantially while changing syllable length by at most $5m$. In [`SyllableBridgeAndDecagonAudit.cpp`](../code/SyllableBridgeAndDecagonAudit.cpp), `enum_syl_moves` enumerates **every** single-step syllable fifth-power transition $L^5 \cdot \mathrm{rot}_i(w)$ across all even $m \ge 2$, both starting factors, and all $n$ cuts within any requested syllable headroom `max_growth >= 0` (covering both $k \ge m$ periodic prefix cancellations and $0 \le k < m$ partial/zero-overlap bridges; Part 1 unit-tests single-step completeness against brute-force enumeration of all $2(4^2 + 4^4 + 4^6) = 8,736$ roots across all $36$ cuts of $J_2$ at `max_growth = 0` and `10` plus the $n = 4, k = n - 1$ vertex-stabilizer folding boundary case, calling the two-spelling verifier `verify_move_in_c5c5` in both $C_5 * C_5$ and signed $F_2$ on every emitted transition as well as every step of any collapsing trace).

Calibrating against $J_1 = \mathrm{aabAABaBBabAbbABababABABaBabAbABabbabABBAB}$ (`36` syllables, proved equal to $1$ in $B(2,5)$) demonstrates two distinct collapse regimes:
- **Exact `cap = 46` fifth-power graph searches (Part 1A `up_steps <= 3`, and Part 1B parameter-free unbounded oscillations):** Expanding shortest syllable lengths first (`cost = 1024 * syl_len + up_used`), $J_1$ collapses to $1$ (`0/36` syllables) in `50` two-spelling-verified moves (`expanded = 3,327, unique = 214,198`) under `max_syl_cap = 46, max_up_steps = 3` starting from `pos = 0, r = BA`, and in **`34` verified moves** (`expanded = 1,421, unique = 398,074`) in the **parameter-free unbounded-oscillation `|w|_syl <= 46` fifth-power graph** (`up_steps` unrestricted).
- **Filtered `1,341,504`-bridge + `512`-state capped non-increasing tie-cascade screen (Part 3, `--deep`):** Across all $36$ cuts and both starting factors for $m = |r|_{\mathrm{syl}} \in \{2, 4, 6, 8\}$, there are $36 \times 2 \times \sum_{k=1}^4 4^{2k} = 36 \times 2 \times (16 + 256 + 4,096 + 65,536) = \mathbf{5,033,088}$ raw $(p, r)$ pairs. Excluding proper-square roots $r = u^2$ at $m = 4$ (`32` roots) and $m = 8$ (`512` roots) leaves $32 + 480 + 8,192 = 8,704$ primitive $m \le 6$ roots tested across all $36$ cuts (`313,344` unfiltered bridges) and $130,560$ primitive $m = 8$ roots; restricting $m = 8$ roots to matching junction factor (`18` cuts: `2,350,080` pairs) and post-bridge cyclic syllable length $\le 36 + 36 = 72$ retains `1,028,160` $m = 8$ bridges, totaling **`1,341,504` filtered bridges**. Each post-bridge state is followed by a shortest-first non-increasing (`max_growth = 0`) syllable BFS capped at `512` visited tie states (`max_tie_Component = 512`), tracking separately strict syllable **drops** (`< 36`), full **collapses** to the identity (`= 0`), and **clipped** tie plateaus (hitting the `512`-state cap without reaching `0`). On $J_1$, **`795` bridges drop strictly below `36` syllables, of which `769` collapse all the way to `0/36` (`1`)** (`clipped = 258,623`, e.g. `pos = 28, r = aBBaBaB`, peaking at `66` syllables before cascading monotonically to `0`).

### 1.2 Exact `cap = 46` Component Exhaustions and Filtered `1,341,504`-Bridge Screens on the Six Open Targets

Running the exact same calibrated searches on all six open 36-syllable $R(2,5)$-trivial targets — including both `(cap = 46, up_steps <= 3)` (with an explicit regression check confirming `(ba)^5` at canonical 0-based cut `5` of $J_2$ reaches its `46`-syllable image in `min_up = 1` step) and the **parameter-free unbounded-oscillation `|w|_syl <= 46` graph** — exhausts 100% of every reachable component with zero syllable drop below `36/36`:

| Target ($F_2$ length) | Cyc. syl. | Part 1A exact (`cap = 46`, `up <= 3`) | Part 1B exact (`cap = 46`, unbounded `up`) | Part 3 `--deep` filtered $m \le 8$ screen (`1,341,504` bridges, tie cap `512`) |
|---|---:|---|---|---|
| **$J_1$ (`42`, control)** | `36` | **`COLLAPSED` (`0/36`, `50` moves, `pos=0 r=BA`)** | **`COLLAPSED` (`0/36`, `34` moves, `pos=0 r=BA`)** | **`0/36` (`drops=795`, `collapses=769`, `clipped=258,623`)** |
| $S_{1,44}$ / `pos60Q` (`44`) | `36` | `EXHAUSTED` (`30,393` states, `36/36`) | `EXHAUSTED` (`31,615` states, `36/36`) | `36/36` (`drops=0`, `collapses=0`, `clipped=32,258`) |
| Shlepkin `#1845` (`43`) | `36` | `EXHAUSTED` (`26,917` states, `36/36`) | `EXHAUSTED` (`27,270` states, `36/36`) | `36/36` (`drops=0`, `collapses=0`, `clipped=34,118`) |
| Shlepkin `#1906` (`43`) | `36` | `EXHAUSTED` (`26,917` states, `36/36`) | `EXHAUSTED` (`27,270` states, `36/36`) | `36/36` (`drops=0`, `collapses=0`, `clipped=34,118`) |
| $J_2$ (`42`) | `36` | `EXHAUSTED` (`115,248` states, `36/36`) | `EXHAUSTED` (`115,572` states, `36/36`) | `36/36` (`drops=0`, `collapses=0`, `clipped=323,970`) |
| $E_-$ (`42`) | `36` | `EXHAUSTED` (`17,996` states, `36/36`) | `EXHAUSTED` (`19,105` states, `36/36`) | `36/36` (`drops=0`, `collapses=0`, `clipped=14,208`) |
| $L_{47}$ (`47`) | `36` | `EXHAUSTED` (`77,995` states, `36/36`) | `EXHAUSTED` (`78,639` states, `36/36`) | `36/36` (`drops=0`, `collapses=0`, `clipped=204,492`) |

In Part 4 (`--deep` / `--part4`, parameter-free unbounded-oscillation `max_syl_cap = 48` with no `up_steps` limit), **100% of every `|w|_syl <= 48` fifth-power connected component is also finite and completely exhausted** (`min_syl = 36/36`): `197,463` states for $S_{1,44}$, `173,433` for `#1845`, `173,433` for `#1906`, `698,324` for $J_2$, `119,307` for $E_-$, and `477,997` for $L_{47}$ (versus $J_1$ collapsing to `0/36` in `34` moves, `expanded = 1,421, unique = 943,116`).

*(Interpretation guardrail: Parts 1B and 4 establish unconditional completeness inside the `|w|_syl <= 46` and `|w|_syl <= 48` fifth-power syllable graphs — no sequence of fifth-power multiplications keeping intermediate cyclic syllable lengths $\le 48$ can reduce any of the six open targets below `36` syllables, whereas $J_1$ collapses in `34` moves — while Part 3 is a filtered, `512`-tie-state-capped single-bridge screen up to $m \le 8$. Neither rules out higher-headroom syllable bridges $> 48$ or proves non-triviality in $B(2,5)$.)*

---

## 2. Lower Central Series Stabilization, 33 Signed Frattini Roots, and Conjugator-Growth Localization (`BF10`, `BFX3`)

### 2.1 Nilpotent Stabilization and Bounded-Root Completeness

Let $G$ be any group, $N \triangleleft G$ a normal subgroup, and $\mathrm{lcs}_0(G) = \top,\; \mathrm{lcs}_{k+1}(G) = [G, \mathrm{lcs}_k(G)]$ (`lcs G c` $= \gamma_{c+1}(G)$ in 1-based lower central series numbering, so $c = 12$ corresponds to $\gamma_{13}(G)$). In [`lean/BridgeGrowthAndDecagon.lean`](../lean/BridgeGrowthAndDecagon.lean) (§1):
- `lcs_quotient_eq_of_stabilize` and `lcs_le_sup_of_stabilize` prove by induction that if $\gamma_{c+2}(G/N) = \gamma_{c+1}(G/N)$ (or in particular if $\gamma_{c+1}(G/N) = \bot$), then $\gamma_{d+1}(G) \le N \sqcup \gamma_{c+1}(G)$ fails to grow — rather, pulling back stabilization gives $\gamma_{c+1}(G) \le N \sqcup \gamma_{d+1}(G)$ for **every** $d \in \mathbb{N}$!
- Consequently (`mem_sup_lcs_all_degrees`, `normalClosure_fifth_powers_all_degrees`), if $N = \langle\!\langle S^5 \rangle\!\rangle \triangleleft F_2$ makes $F_2 / (N \gamma_{14}(F_2))$ nilpotent of class $\le 12$, then **every** word $w \in N \gamma_{13}(F_2)$ (every $R(2,5)$-trivial word) ALREADY lies in $\langle\!\langle S^5 \rangle\!\rangle \cdot \gamma_{d+1}(F_2)$ for **all** $d \ge 1$!

As computed in [`../../burnside-joint/code/Central.mjs`](../../burnside-joint/code/Central.mjs) and recorded in [`../../burnside-guide/LIMITS.md`](../../burnside-guide/LIMITS.md) (item 3, `BFI4`), a finite dictionary $S_{33}$ of **`33` signed Frattini basis roots** spans the 33-dimensional Frattini central quotient ladder and cuts out the full $5^{34}$ group $R(2,5) = F_2 / (\langle\!\langle S_{33}^5 \rangle\!\rangle \gamma_{13}(F_2))$, stabilizing $\gamma_{13} = \gamma_{14}$ ([`SyllableBridgeAndDecagonAudit.cpp`](../code/SyllableBridgeAndDecagonAudit.cpp) Part 0 independently checks the lengths $|r| \le 7$ $F_2$ letters, max cyclic syllable length `6`, and HWW vanishing $r^5 = 1$ in $R(2,5)$ of all 33 roots). Therefore:
1. **Refutation of root-length growth obstructions (`BFX3`):** Any argument claiming that an $R(2,5)$-trivial word $w$ requires fifth-power roots of unbounded length $|r_i| \to \infty$ merely to solve $w \equiv \prod_i g_i r_i^{\pm 5} g_i^{-1} \pmod{\gamma_{d+1}(F_2)}$ as $d \to \infty$ is false — roots of length $\le 7$ (`6` syllables) already suffice at **every** nilpotent degree $d \ge 1$.
2. **Localization to factor count or conjugator length (`BF10`):** In [`BridgeGrowthAndDecagon.lean`](../lean/BridgeGrowthAndDecagon.lean) (§2), `length_freeRed_le`, `conjFifthWord_length`, `evalWord_conjFifthProd_eq_one`, and `total_conjugated_length_ge_of_magnus_remainder` formalize the triangle inequality for free-group remainder words (`Thin.md` Case A): whenever $w \cdot \left(\prod_{i=1}^k g_i r_i^{\pm 5} g_i^{-1}\right)^{-1} \in \gamma_{d+1}(F_2) \setminus \{1\}$ (so every freely reduced representative of the non-empty $\gamma_{d+1}(F_2)$ remainder has length $\ge L_{\min}(d)$; by Fox/Magnus expansion every $u \in \gamma_{d+1}(F_2) \setminus \{1\}$ has $|u| \ge d + 1$, and even sharper lower bounds hold for higher central weights),
   $$L_{\min}(d) \;\le\; |w| + \sum_{i=1}^k \bigl(5 |r_i| + 2 |g_i|\bigr).$$
   Under any $B$-bounded root dictionary $|r_i| \le B$ (`B = 7` for $S_{33}$), `bounded_roots_force_conjugator_or_count_growth` gives
   $$L_{\min}(d) \;\le\; |w| + 5 B k + 2 \sum_{i=1}^k |g_i|,$$
   and under any simultaneous factor-count bound $k \le M$, `bounded_roots_and_count_force_conjugator_growth` forces linear conjugator-sum divergence $2 \sum_{i=1}^k |g_i| \ge L_{\min}(d) - |w| - 5 B M$ unless the remainder vanishes identically in $F_2$ ($w \in \langle\!\langle S^5 \rangle\!\rangle$).

---

## 3. Two-Syllable Decagon Curvature (`(3/5, 1/5, 0)` Gauss–Bonnet) and Exact 64-Subset Partial Stallings Classification (`BF11`)

### 3.1 Cross-Edge Length-1 Lemma, Three-Singleton Spoke Obstruction, and `(3/5, 1/5, 0)` Gauss–Bonnet Theorem

In [`../../burnside-star/notes/Geometry.md`](../../burnside-star/notes/Geometry.md) (`codex-2127`, row `M`), the one-letter product presentation $G_2 = \langle a, b \mid a^5, b^5, (ab)^5, (ab^{-1})^5 \rangle$ was shown to have free star subgroup $H_{G_2} \cong F_5$ via $(1/2, 0)$ combinatorial Gauss–Bonnet on reduced disk diagrams over the Bass–Serre tree of $C_5 * C_5$ (every $(ab^{\pm 1})^5$ decagon has $10$ Bass–Serre edges and alternating turns $\pm 1 \pmod 5$).

Extending $G_2$ by the diagonal two-syllable fifth powers $(a^2 b^2)^5 = (a^2 b^{-2})^5 = 1$ gives
$$G_{2,\mathrm{diag}} \;=\; \bigl\langle a, b \;\big|\; a^5,\; b^5,\; (ab)^5,\; (ab^{-1})^5,\; (a^2 b^2)^5,\; (a^2 b^{-2})^5 \bigr\rangle.$$
Every relator face is STILL a **10-edge decagon** in the Bass–Serre tree of $C_5 * C_5$: Type-I faces $(ab^{\pm 1})^5$ have turns in $\{\pm 1\} \pmod 5$, while Type-II faces $(a^2 b^{\pm 2})^5$ have turns in $\{\pm 2\} \pmod 5$. Because $(+1) + (+2) = 3 \not\equiv 0$ and $(+1) + (-2) = -1 \not\equiv 0 \pmod 5$, two faces of opposite types can share a single Bass–Serre edge (`CROSS` edge of length $1$), breaking the naive $(1/2, 0)$ corner assignment (`10` `CROSS` edges give $4 - 10 + 10(3/5) = 0$ if $\beta_{\mathrm{sing}} = 3/5$ and $\beta_{\mathrm{pair}} = 1/5$!).

In [`BridgeGrowthAndDecagon.lean`](../lean/BridgeGrowthAndDecagon.lean) (§3, `cross_turn_sum_ne_zero` through `disk_diagram_two_five_edge_boundary_faces`), we establish the exact turn algebra and `(3/5, 1/5, 0)` Gauss–Bonnet theorem for $G_{2,\mathrm{diag}}$:
1. **Cross-edge length-1 lemma (`cross_turn_sum_ne_zero`):** If $t_1 \in \{\pm 1\}$ and $t_2 \in \{\pm 2\}$ in $\mathbb{Z}/5\mathbb{Z}$, then $t_1 + t_2 \ne 0$. Hence any shared edge between a Type-I face and a Type-II face cannot fold across a valence-2 interior vertex and has exact length $1$ (`singleton` segment).
2. **Trivalent turn pairing (`trivalent_turn_singleton_and_pairs`) and Three-Singleton Spoke Obstruction (`three_singleton_spoke_not_cancel`):** At any valence-3 interior vertex $t_1 + t_2 + t_3 = 0 \pmod 5$ over $\{\pm 1, \pm 2\}$, one turn lies in $\{\pm 1\}$ and two equal turns lie in $\{\pm 2\}$ ($t_2 = t_3 \equiv 2 t_1$, e.g. $1 + 2 + 2 \equiv 0$), or one lies in $\{\pm 2\}$ and two equal turns lie in $\{\pm 1\}$ ($2 \cdot 2 \equiv -1$, e.g. $-2 + 1 + 1 \equiv 0$). Thus the unique opposite-type face sees two `c1` (`CROSS`, length $1$) sides meeting at a corner of weight $\beta(c_1, c_1) = 3/5$, while each of the two same-type faces sees one `c1` side and one same-type side (`s1` of length $1$ or `s2` of length $2$, subdividing any longer same-type arc into length-1 and length-2 pieces) meeting at a corner of weight $\beta(c_1, s_k) = 1/5$, with $\beta(s_j, s_k) = 0$ between same-type pieces and $3/5 + 1/5 + 1/5 = 1 = 4 - \deg(v)$ at every trivalent interior vertex!
3. **Unconditional `(3/5, 1/5, 0)` Gauss–Bonnet curvature bounds (`disk_gauss_bonnet_master`, `interior_face_curvature_le_zero`, `multi_exterior_face_curvature_le_zero`, `single_exterior_ge_six_curvature_le_zero`, `disk_diagram_two_five_edge_boundary_faces`):** Across all $9$ pairs $(s_1, s_2) \in \{\mathrm{c1}, \mathrm{s1}, \mathrm{s2}\}^2$, the pointwise inequality
   $$\beta(s_1, s_2) \;\le\; 1 - \frac{L(s_1) + L(s_2)}{5}$$
   holds unconditionally (`3/5 <= 3/5` for `(c1, c1)`, `1/5 <= 3/5` for `(c1, s1)`, `1/5 <= 2/5` for `(c1, s2)`, and `0 <= 1/5` for `(s2, s2)`). Summing around any interior decagon (`e_D = 0`, $\sum_{k=1}^{i_D} L(s_k) \ge 10$) gives
   $$K(D) \;=\; 4 - i_D + \sum_{k=1}^{i_D} \beta(s_k, s_{k+1}) \;\le\; 4 - \frac{2}{5} \sum_{k=1}^{i_D} L(s_k) \;\le\; 0,$$
   with equality $K(D) = 0$ only for the pure-cross decagon $(\mathrm{c1})^{10}$ — whose spoke neighbors cannot cancel across three consecutive singletons in the interior because $(2 \alpha) + (2 \alpha) = 4 \alpha \ne 0 \pmod 5$ (`three_singleton_spoke_not_cancel`). Furthermore, every boundary face with $e_D \ge 2$ satisfies $K(D) \le 4 - 2 e_D \le 0$ (`multi_exterior_face_curvature_le_zero`), and every boundary face with $e_D = 1$ and $L_{\mathrm{int}} \ge 6$ satisfies $K(D) \le 0$ (`single_exterior_ge_six_curvature_le_zero`).
   - **Single-face exception (`f = 1`) vs. multi-face blocks (`f >= 2`):** A single-face disk diagram ($f = 1$) has $e_D = 1,\; i_D = 0,\; K(D) = 4 - 0 - 1 = 3 > 2$, exposing all $10$ Bass–Serre edges ($9$ interior syllable turns) on $\partial \Delta$. On any **multi-face** ($f \ge 2$) 2-connected suppressed disk block, every face has $i_D \ge 1$, so every positive-curvature face satisfies $e_D = 1,\; 1 \le i_D \le L_{\mathrm{int}} \le 5,$ and $K(D) \le 2$ (`nonempty_chain_delta_le_neg_two`). In Lean (`BridgeGrowthAndDecagon.lean` lines 520–522), `disk_diagram_two_five_edge_boundary_faces` proves the rational-list pigeonhole bound: for any `curvs : List ℚ` with `4 ≤ curvs.sum` and `∀ k ∈ curvs, k ≤ 2`, at least two entries satisfy `0 < k`. Combined with `disk_gauss_bonnet_master` ($\sum_D K(D) \ge 4$), **every multi-face 2-connected reduced disk block over $G_{2,\mathrm{diag}}$ has at least two boundary faces leaving $\ge 5$ consecutive Bass–Serre edges ($\ge 4$ interior syllable turns) exposed on $\partial \Delta$**.

### 3.2 Exact Partial Stallings Table Statistics Across All $2^6 = 64$ Two-Syllable Extensions of $G_2$

There are $8$ cyclically reduced two-syllable fifth-power decagons up to rotation and inverse: the two $G_2$ relators $\{\mathrm{ab}, \mathrm{aB}\}$ and the six higher-exponent decagons $\{\mathrm{aab}, \mathrm{aaB}, \mathrm{abb}, \mathrm{aBB}, \mathrm{aabb}, \mathrm{aaBB}\}$. In [`SyllableBridgeAndDecagonAudit.cpp`](../code/SyllableBridgeAndDecagonAudit.cpp) (Parts 2 & 2B), `run_and_verify_decagon_stallings` builds partial Stallings $F_5(v_0, \dots, v_4)$-weighted transition tables by folding completions whenever a prefix of `min_syl` consecutive decagon syllables is already readable in the partial graph (skipping prefixes not yet readable at line 924) and independently checking every readable relator prefix and vertex loop in $F_5$:
- **Why partial-table closure alone does not prove $H \cong F_5$:** Because unreadable prefixes are skipped during partial table construction, concluding $H \cong F_5$ in the corresponding group presentation requires a van Kampen diagram reduction theorem guaranteeing a readable boundary prefix of at least `min_syl` syllable turns in every minimal diagram. For $G_2$ alone, $(1/2, 0)$ curvature ([`Geometry.md`](../../burnside-star/notes/Geometry.md) lines 94–109) forces $\ge 6$ exposed Bass–Serre edges $= \mathbf{5}$ interior syllable turns (`min_syl = 5` closes at `136` states / `80` prefixes, and `min_syl = 4` also closes for $G_2$ at `1,168` states). By contrast, on $G_{2,\mathrm{diag}}$, `(3/5, 1/5, 0)` curvature forces $\ge 5$ exposed Bass–Serre edges $= \mathbf{4}$ interior syllable turns (a boundary decagon with five `c1` interior edges has $K(D) = 4 - 6 + 4(3/5) = 2/5 > 0$); at `min_syl = 4` the partial table for $G_{2,\mathrm{diag}}$ hits the `20,000`-state cap (`0` $F_5$ conflicts), whereas at `min_syl = 5` (`6` exposed edges) it closes at `364` states (`320` matched prefixes). Moreover, the four asymmetric decagons (`aab, aaB, abb, aBB`) mix $\pm 1$ and $\pm 2$ turns within the same decagon and lie outside the two-type turn algebra of §3.1, while the full 8-decagon table $G_{\text{2-syl}}$ requires `min_syl = 6` turns to close finitely. Accordingly, the results below record **strictly the partial-table closure and zero-$F_5$-conflict statistics**; whether $H \cong F_5$ holds in $G_{2,\mathrm{diag}}$ (closing the 4-turn vs. 5-turn gap) or its extensions remains open.
- **64-subset partial-table census at `min_syl = 5` (`cap = 20,000` states):** **Zero** subsets among all $2^6 = 64$ extensions of $G_2$ produce an $F_5$ loop-weight conflict before closure or cap, and **exact `34 / 64` subsets** close finitely within `20,000` states:
  - All $3 \times 3 \times 3 = 27$ subsets picking at most one relator from each inverse-conjugate pair $\{\mathrm{aab}, \mathrm{aaB}\}$, $\{\mathrm{abb}, \mathrm{aBB}\}$, $\{\mathrm{aabb}, \mathrm{aaBB}\}$ (from `136` states for $G_2$ up to `9,655` states for $G_2 + \{\mathrm{aab}, \mathrm{abb}, \mathrm{aabb}\}$ and $G_2 + \{\mathrm{aaB}, \mathrm{aBB}, \mathrm{aaBB}\}$);
  - $G_2 + \{\mathrm{aab}, \mathrm{aaB}\}$ (`2,136` states) and $G_2 + \{\mathrm{abb}, \mathrm{aBB}\}$ (`4,998` states);
  - $G_{2,\mathrm{diag}} = G_2 + \{\mathrm{aabb}, \mathrm{aaBB}\}$ (`364` states, `320` matched prefixes), plus its four 5-relator extensions by a single asymmetric relator: $G_{2,\mathrm{diag}} + \mathrm{aab}$ (`607`), $G_{2,\mathrm{diag}} + \mathrm{aaB}$ (`607`), $G_{2,\mathrm{diag}} + \mathrm{abb}$ (`1,938`), and $G_{2,\mathrm{diag}} + \mathrm{aBB}$ (`1,938`).
- **8-decagon partial-table closure at `min_syl = 6`:** At `min_syl = 6` ($\ge 6$ readable decagon syllable turns), the partial Stallings table for all $8$ two-syllable decagons simultaneously ($G_{\text{2-syl}}$) closes finitely at **`240` states** (`240` matched prefixes, `0` $F_5$ loop-weight conflicts).

---

## 4. Exact $\mathbb{Z} * C_5$ Hall–Petresco Double-Commutator Equivalence, Counter-Rotating Five-Squares Equivalence, and Audit of the 27th Character (`BF12`–`BF13`, `BFX4`–`BFX5`)

### 4.1 Two-Fifth-Power Hall–Petresco Reduction of $J_2$ to $[q, r] = [p^{-1}, s]$

Starting from the five-conjugate factorization $J_2 = \prod_{j=0}^4 (b^{-j} a b^{3j}) c (b^{-j} a b^{3j})^{-1}$ ($c = a b a^{-1} b^{-1}$) modulo $b^5 = 1$ alone (`BF6`), put
$$d = a c a^{-1},\quad y_1 = a b^3 a^{-1},\quad t = b^{-1} y_1,\quad h = d t = \mathrm{aabABABaBBA}\;\;(11\text{ letters in }\mathbb{Z} * C_5,\; 8\text{ cyclic syllables}),$$
$$k_1 = t^{-1} y_1^{-1} t y_1,\quad k_2 = t^{-1} y_1^{-2} t y_1^2,\quad p = h k_1 h^{-1},\quad q = h^2 k_2 h^{-2},\quad r = h^{-2} y_1^2 h^{-2},\quad s = h^{-1} y_1 h^{-1}.$$
In [`BridgeGrowthAndDecagon.lean`](../lean/BridgeGrowthAndDecagon.lean) (§4, `j2Word_hall_petresco_in_Z_star_C5`, `j2Word_eq_one_iff_double_commutator`, `j2Word_three_element_cocycle_form`, independently replayed in [`SyllableBridgeAndDecagonAudit.cpp`](../code/SyllableBridgeAndDecagonAudit.cpp) Part 0B):
1. **Exact $\mathbb{Z} * C_5$ identity (using ONLY $b^5 = 1$):**
   $$p^{-1} h^{-1} J_2 h p \;=\; q \cdot \mathbf{h^5} \cdot r q^{-1} r^{-1} \cdot s p^{-1} s^{-1} p.$$
2. **Two-fifth-power double-commutator equivalence:** Assuming **only** $b^5 = 1$ and $h^5 = 1$ (two fifth powers total!),
   $$J_2 = 1 \;\Longleftrightarrow\; [q, r] = [p^{-1}, s].$$
3. **Three-element cocycle elimination (pure free group $F_2$):** Identically in every group (using zero exponent relations),
   $$q \;=\; (h p h^{-1})\,\bigl((h s^{-1} h^{-2})\, p\, (h s^{-1} h^{-2})^{-1}\bigr), \qquad r \;=\; (h^{-1} s h)\,(h s h^{-1}).$$

### 4.2 Counter-Rotating Orbit Midpoint Five-Squares Equivalence and Class-5 Universal Obstruction

Let $X = b,\; Y = a b a^{-1},\; Z = a^2 b a^{-2},\; D = a^3 b a^{-3},\; E = a^4 b a^{-4}$ be the five $a$-conjugates of $b$, and put
$$T = (X Y Z D^2)^3,\qquad P = T D^{-1},\qquad Q = Y D T^{-1}.$$
In [`BridgeGrowthAndDecagon.lean`](../lean/BridgeGrowthAndDecagon.lean) (§4, `counter_rotating_midpoint_identities`, `j2Word_eq_one_iff_counter_rotating_squares`):
- In every group of exponent dividing $5$, $Q P = Y$ and $P^{-1}$ is the exact group-theoretic midpoint between $D$ and $E$: $P^{-1} D^{-1} P^{-1} = E$.
- Writing $A_i = Z^{-i} Y Z^i$, $L_i = Z^{-i} Y^{-i} X Y^{i+1} Z^{i+1}$, and $V_i = T^i D^{-i}$, the norm identities $(b a)^5 = (b^{-1} a)^5 = (b a^2)^5 = 1$ substituted at $u = a b^i$ induce the shear recurrences $D^{-1} L_i D = L_{i-1}$ and $D^{-1} A_i D = L_{i-1} A_{i+1} L_i^{-1}$, whence $L_i = V_i^{-1} V_{i+2}$ (note: $V_i^{-1}$, correcting an OCR typo $V_{i-1}$ in external notes) and $V_i A_i V_{i+1}^{-1} = T^{-i} Q T^i$.
- Telescoping $J_2^{-1} = (L_0 A_1^2)(L_2 A_3^2)(L_4 A_0^2)(L_1 A_2^2)(L_3 A_4^2)$ proves that in every group of exponent dividing $5$,
  $$J_2 = 1 \;\Longleftrightarrow\; \prod_{j \in [0, 2, 4, 1, 3]} (P_j Q_j)^2 = 1, \qquad P_j = T^j P T^{-j},\;\; Q_j = T^{-j} Q T^j.$$
- **Universal class-5 obstruction on independent generators (`BFX4`, verified in `SyllableBridgeAndDecagonAudit.cpp` Part 0B):** For three **independent** generators $(T, P, Q)$ of the free group $F_3$, put $F(m) = \prod_{j \in [0, 2, 4, 1, 3]} (P_j Q_j)^m$. Under the Magnus expansion into $\mathbb{F}_5\langle A, B, C\rangle / I^6$ ($T = 1+A,\; P = 1+B,\; Q = 1+C$, $I = (A, B, C)$), degrees $1 \dots 4$ of $F(m) - 1$ vanish identically for $m \in \{\pm 1, \pm 2\}$. Note first that **$F(\pm 1) \notin F_3^5 \gamma_6(F_3)$**: in every fifth power $(\alpha A + \beta B + \gamma C)^5$, the monomials `CBCAB` and `ABBCC` share multidegree `(1, 2, 2)` and therefore carry equal coefficients (an equality preserved by products, inverses, and $\gamma_6(F_3)$), whereas on $F(\pm 1)$ the four monomials `[CBCAB, ABBCC, BCAAA, AAABC]` evaluate to `[4, 2, 2, 3]` (`4 != 2`). Now pass to the further class-5 exponent-5 quotient
  $$Q \;=\; F_3 \,\big/\, \bigl\langle\!\bigl\langle F_3^5,\; F(1),\; F(-1),\; \gamma_6(F_3) \bigr\rangle\!\bigr\rangle$$
  by the **normal closure** of $F(1)$ and $F(-1)$. Because $M(F(\pm 1)) \equiv 1 + M_5(F(\pm 1)) \pmod{I^6}$, conjugation in $F_3$ preserves $M_5(F(\pm 1)) \pmod{I^6}$, so every element in the normal closure $\langle\!\langle F_3^5, F(1), F(-1), \gamma_6(F_3) \rangle\!\rangle$ has degree-5 Magnus term in the $\mathbb{F}_5$-span of $\{(\alpha A + \beta B + \gamma C)^5\}$ together with $M_5(F(1))$ and $M_5(F(-1))$. The linear functional
  $$\ell(f) \;=\; 3\bigl([CBCAB]f - [ABBCC]f\bigr) - 4\bigl([BCAAA]f - [AAABC]f\bigr) \pmod 5$$
  vanishes identically on all $5^3 = 125$ fifth powers $(\alpha A + \beta B + \gamma C)^5$ **and** on $M_5(F(\pm 1))$ ($3(4 - 2) - 4(2 - 3) = 10 \equiv 0 \pmod 5$), hence vanishes on $\langle\!\langle F_3^5, F(1), F(-1), \gamma_6(F_3) \rangle\!\rangle$, while on $F(\pm 2)$ (`[4, 2, 3, 2]`) it evaluates to **$\ell(M_5(F(\pm 2))) = 2 \ne 0$**! Thus $F(2) \ne 1$ in $Q$: even imposing $F(1) = F(-1) = 1$ as normal relations on an exponent-5 triple $(T, P, Q)$ does **not** imply $F(2) = 1$ at nilpotency class $5$; any proof (or refutation) of $J_2 = 1$ in $B(2,5)$ must use the specific dihedral/norm coupling of $(T, P, Q)$ inside $\langle X, Y, Z, D, E \rangle$.

### 4.3 Audit of the 27th Character of $K$ and Refutation of 1-Spinal $\mathrm{Aut}(T_5)$ Separation (`BF13`, `BFX5`)

In [`../../burnside-star/notes/circuits/StarCircuits.md`](../../burnside-star/notes/circuits/StarCircuits.md) (§9, `codex-2127`, row `R`) and [`../../burnside-star/rank/Character27.md`](../../burnside-star/rank/Character27.md) (rows `S`–`Z`), $K = \langle v_0, \dots, v_4, D^5 \rangle \le C_5 * C_5$ carries the 16-root difference subspace $W_L \le H_1(K; \mathbb{F}_5)$ generated by $p_x(q) - p(q)$ ($x \in D$) for
$$L_{16} = \{\mathrm{AB,\; Ab,\; AAB,\; AAb,\; ABB,\; Abb,\; AABB,\; AAbb,\; ABAb,\; ABab,\; AAbAB,\; AAbaB,\; ABaBB,\; ABabb,\; AABBAB,\; AAbbAB}\}.$$
If $B(2,5)$ is finite, $p(\mathrm{ABaB}) \in W_L$; equivalently, any $\mathbb{F}_5$-character of $K$ constant on each of the 16 $D$-conjugacy families of fifth powers in $L_{16}$ and non-vanishing on $(\mathrm{ABaB})^5$ proves $B(2,5)$ is infinite. Auditing external heuristic proposals against `StarCircuits.md` §9 and `Character27.md` establishes two sharp guardrails:
1. **Why the $R(2,5)$-induced space has dimension $26$ (`4 + (31 - 9) = 26`, NOT `34 - 8 = 26`):** An external heuristic proposed that $26$ arises as $\log_5 |R(2,5)| - \log_5 |M(2,5)| = 34 - 8 = \dim R(2,5)''$. That identification is false: $R(2,5)''$ is non-abelian of order $5^{26}$ (not an $\mathbb{F}_5$-vector space of characters on $B(2,5)$), and the 26 characters live on the free subgroup $K \le C_5 * C_5$, not on $R(2,5)$. As proved in `StarCircuits.md` §9 (lines 291–292), the exact dimension formula on $K_R$ is
   $$\dim \bigl(H_1(K_R; \mathbb{F}_5) / W_L\bigr) \;=\; \dim H_1(G; \mathbb{F}_5) + \dim(E / U) \;=\; 4 + (31 - 9) \;=\; 26,$$
   where $1 \to E \to \widetilde{R} \to R(2,5) \to 1$ ($\dim E = 31$), $G = H_R$ ($|G| = 5^{12}$, $\dim H_1(G; \mathbb{F}_5) = 4$), and $U = E \cap \widetilde{G}' \widetilde{G}^5$ ($\dim U = 9$). Moreover, `Character27.md` (`codex-2127`) already reduced the existence of a 27th character in the Jordan-extension plane $(\alpha \lambda_1 + \beta \lambda_2) c$ on $M = A / A'$ ($6 \le \dim M \le 9$) to $\dim M \ge 7 \iff \{S_2, S_{-2}\} \not\subseteq A'$, with $(\mathrm{ABaB})^5$ separation equivalent to $Y = [v_0^{-1}, [v_0^{-1}, v_0 v_2 v_1^{-2}]] \notin A'$.
2. **Complete failure of 1-spinal $\mathrm{Aut}(T_5)$ tree automata (`BF13`, `BFX5`):** An external heuristic proposed separating $W_L$ (or constructing infinite exponent-5 quotients covering $L_{16}$) via Gupta–Sidki-style 1-spinal automata on the 5-ary rooted tree $T_5$, with $a$ acting as the root 5-cycle $(0\;1\;2\;3\;4)$ and $b = (a^{e_0}, a^{e_1}, a^{e_2}, a^{e_3}, b)$ ($e_i \in \mathbb{F}_5$, $e_0 + e_1 + e_2 + e_3 \equiv 0 \pmod 5$ so $b^5 = 1$).
   - **Algebraic proof (`spinal_wreath_ba_pow_five_collapse` in [`BridgeGrowthAndDecagon.lean`](../lean/BridgeGrowthAndDecagon.lean)):** Although the full automorphism group of $T_5$ is $\mathrm{Aut}(T_5) \cong \mathrm{Aut}(T_5) \wr S_5$, both the root 5-cycle $a$ and any root-fixing spinal automaton $b$ lie inside the cyclic-root-permutation subgroup $\mathrm{Aut}(T_5) \wr C_5 \le \mathrm{Aut}(T_5)$. Under this cyclic wreath recursion, the 0-th subtree projection of $(b a)^5 = ((a^{-1} b^{-1})^{-1})^5 = (\mathrm{AB})^{-5}$ is $a^{e_0} a^{e_1} a^{e_2} a^{e_3} b = a^{e_0 + e_1 + e_2 + e_3} b$. When $e_0 + e_1 + e_2 + e_3 \equiv 0 \pmod 5$, $(b a)^5 = 1$ forces $b = 1$ immediately! By $a \leftrightarrow b$ symmetry, swapping the rooted and spinal roles fails identically on $(a b)^5 = 1$.
   - **Exhaustive depth-4 check (`SyllableBridgeAndDecagonAudit.cpp` Part 0B):** Across all $5^4 - 1 = 624$ nontrivial 1-spinal directives $(e_0, e_1, e_2, e_3) \in \mathbb{F}_5^4 \setminus \{0\}$ acting on the $5^4 = 625$ leaves at depth $4$ (even dropping $\sum e_i \equiv 0$, since $\sum e_i \not\equiv 0$ only shifts the failure to depth $\ge 2$, while $b^5 = 1$ still holds when $b$ fixes the spine and $a^5 = 1$!), **`0 / 624`** satisfy $(\mathrm{AB})^5 = 1$ or $(\mathrm{Ab})^5 = 1$, and the maximum number of $L_{16}$ short roots whose fifth powers vanish at depth $4$ is **`6 / 16`** (attained e.g. at `(0, 1, 1, 0)`).

---

## 5. Replay Commands

From `research/burnside-frontier` (after `./scripts/packages.sh research/burnside-5` once at the repo root):

~~~sh
python3 lean/verify.py
(
  set -euo pipefail
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT
  c++ -O3 -std=c++17 -Wall -Wextra -Werror code/SyllableBridgeAndDecagonAudit.cpp -o "$tmp/sba"
  "$tmp/sba"
)
~~~

To replay the OpenMP 64-subset `min_syl = 5` partial-table classification, filtered `1,341,504`-bridge (`512`-tie-state capped) screens across all 7 targets, and `max_syl_cap = 48` unbounded-oscillation search on a multicore Linux host:

~~~sh
(
  set -euo pipefail
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT
  g++ -O3 -std=c++17 -fopenmp -Wall -Wextra -Werror code/SyllableBridgeAndDecagonAudit.cpp -o "$tmp/sba"
  "$tmp/sba" --deep
)
~~~
