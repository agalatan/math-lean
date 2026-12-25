# Auxiliary routes and quotient invariants

[gemini-a631 · task #869](https://github.com/agalatan/math-lean/issues/869).
Paths below are relative to `research/burnside-compute` unless linked directly.
Write $F = F(a, b)$ with capitals `A`, `B` for inverses, $B = F / F^5$ for the
ordinary two-generator Burnside group of exponent five, $R = R(2, 5)$ for its
largest finite quotient ($|R| = 5^{34}$), and $N = \ker(F \twoheadrightarrow R)$.
Status labels (`**Lean**`, `**P**`, `**C**`, `**N**`, `**open**`) follow
[`docs/RESEARCH.md`](../../../docs/RESEARCH.md). **Finiteness of $B(2, 5)$
remains open.**

---

## 1. Sum-of-squares spectral pincer (`engine/sos_sdp.cpp`, `finiteness/sos_pincer.py`)

### Mathematical formulation and when it applies

Set $p = [b, a]$, $q = [p, a]$, $c = q^{a^2}$, $d = q^{a^3}$, and
$V = \langle c, d \rangle \le B$ (conjugate by $a^{-2}$ to
$V_0 = \langle q, q^a \rangle$, whose image in $R$ is the order-$125$
exponent-$5$ Heisenberg group). Define the group-ring elements in $\mathbb{Q}[F]$
using balanced power sums $N_g = 1 + g + g^2 + g^{-2} + g^{-1}$:

$$
\Delta = 10 - N_c - N_d, \qquad A = 5 - \Delta, \qquad X = A^2,
$$

$$
L = 3\Delta^2 - 8\Delta, \qquad W = (X - 5)(12X - 157) = 12X^2 - 217X + 785.
$$

Any group-ring decomposition in $\mathbb{Q}[F]$ modulo verified fifth-power
relations $u_k v_k^{-1} = \prod_j r_{k,j}^5$,

$$
Y + \lambda \cdot 1 \;=\; \sum_{r} w_r\,\xi_r^* \xi_r + E \qquad (w_r \ge 0,\; Y \in \{L, W\}),
$$

pushes forward to $\mathbb{Q}[B]$ and compresses via orthogonal projection
$P_V : \ell^2(B) \twoheadrightarrow \ell^2(V)$ (since
$P_V \xi^* \xi P_V = (\xi P_V)^*(\xi P_V) \succeq 0$ and
$\|P_V \bar{E} P_V\|_{\mathcal{B}(\ell^2(V))} \le \|E\|_1$) to the operator
bound $(Y + \rho \cdot I)\big|_{\ell^2(V)} \succeq 0$, where
$\rho := \lambda + \|E\|_1$ is the **certified SOS cost**.

This route applies whenever one seeks a **quantitative certificate of finiteness**
without requiring an exact word collapse to $\varepsilon$:

- **Target $L$:** Under the walk-moment and simultaneous 12-turn coset-clique
  lower bound of [`TWELVE.md`](../../burnside-5/notes/TWELVE.md) (`5.061238`,
  status **C, author only** on the finite moment program), if $B$ is infinite
  then $\inf\operatorname{spec}_{\ell^2(V)} L < -5.061238$. Any exact rational
  SOS + fifth-power certificate with $\rho(L) \le \frac{5061238}{1000000}$
  therefore proves $V$ finite, hence $B$ finite.
- **Target $W$:** Under the degree-4 walk-moment lower bound of
  [`SPECTRAL.md`](../../burnside-5/notes/SPECTRAL.md), if $B$ is infinite then
  $\inf\operatorname{spec}_{\ell^2(V)} W \le -\frac{251251}{5345} \approx -47.006735$.
  Any exact rational SOS + fifth-power certificate with
  $\rho(W) < \frac{251251}{5345}$ proves $B$ finite.

The [priority cuts and walk bounds](SOSCuts.md) give sharper conditional
tests and explain when to run the solver. The verifier retains the two
cutoffs above for its existing verdict. Use `--project-blocks` with
`--certify-sdp` for a separate exact replay after removing cross terms.

### What the code does today

1. **Floating-point ADMM search ([`engine/sos_sdp.cpp`](../engine/sos_sdp.cpp), binary `sos_sdp-v2`, label `N`):**
   - `sos_sdp::solve_sos_sdp` builds the chosen basis $B_0 \subset F$:
     - `--basis v1`: $\{1, c^{\pm 1}, c^{\pm 2}, d^{\pm 1}, d^{\pm 2}\}$ ($m = 9$).
     - `--basis v1a`: `v1` plus $\{a^{\pm 1}, b^{\pm 1}\}$ ($m = 13$).
     - `--basis v2`: `v1` plus all 32 two-syllable products $c^i d^j$ and $d^j c^i$ ($m = 41$).
   - `prove_syl_balance` automatically constructs and verifies exact $F$-proofs
     from $c^5 = d^5 = 1$ balancing multi-syllable words on $\{c, d\}$ (disable
     with `--no-auto-c5-d5`); `--auto-cd-fifths` adds single-power merges from
     $(c^i d^j)^5$, and `--equalities FILE` loads additional JSON triples
     `["u", "v", ["r1", ...]]` verified in $F$ by `verify_equality` before
     merging Union-Find classes.
   - Because $(i, j) \mapsto \operatorname{class}(b_i^{-1} b_j)$ partitions
     $B_0 \times B_0$ into disjoint equivalence classes, $A A^\top$ is diagonal.
     Each ADMM iteration (`--iters`, `--rho`) performs an $O(m^2 + K)$ closed-form
     $\ell_1$ soft-thresholding update and an $O(m^3)$ cyclic Jacobi sweep for
     approximate positive-semidefinite projection, then rounds the matrix to
     integers `gram_int` at denominator `--denom` and ranks unmerged
     $R$-colliding pairs in `top_dual_cuts` by dual multiplier gap (`N`,
     heuristic ranking only).
   - `--oracle-r25-diagnostic` collapses words by their $R(2, 5)$ HWW image to
     test whether the basis suffices on the finite order-125 Heisenberg group
     (`float_rho < 1` for $L$ and `< 47` for $W$ on `v2`, label **N**). Every
     certifier rejects `oracle_r25_diagnostic: true` fail-closed.

2. **Exact rational $L D L^\top$ certifier and lower-pincer checker ([`finiteness/sos_pincer.py`](../finiteness/sos_pincer.py), label `C`):**
   - `verify_baseline_exact()` and `verify_baseline_W_exact()` verify in exact
     `fractions.Fraction` group-ring arithmetic over $F$ (zero fifth-power
     quotients needed inside the balanced square) the baseline identities
     $$L + \frac{16}{3}\cdot 1 = \frac{1}{3}(3\Delta - 4)^*(3\Delta - 4), \qquad W + \frac{9409}{48}\cdot 1 = \frac{1}{48}(24X - 217)^*(24X - 217),$$
     establishing unconditional upper bounds $\rho(L) \le 16/3 \approx 5.333333$
     and $\rho(W) \le 9409/48 \approx 196.020833$ with $\|E\|_1 = 0$.
   - `certify_sos_sdp_json` (`--certify-sdp FILE`) takes a `sos_sdp-v2` JSON
     file, symmetrizes `gram_int / denom` in `exact_rational_ldl_factors`, finds
     a rational diagonal shift making every pivot of exact `Fraction` $L D L^\top$
     strictly positive, re-verifies every fifth-power equality in $F$ inside
     `verify_exact_sos_certificate`, and computes exact rational `shift_exact`,
     `l1_err_exact`, and `rho_exact` with zero floating-point trust.
   - `optimize_twelve_lower_pincer` (`--optimize-lower-J J`) searches a
     $10^{-6}$ rational grid on the $3 \times 3$ Hankel moment matrix of
     $H_\rho(X) = 9X^2 + (6\rho - 274)X + (35 + \rho)^2$ over the walk moments
     $[1, 5, 45, 485, 5725, 71525, 929805 + 5J]$ from [`TWELVE.md`](../../burnside-5/notes/TWELVE.md)
     and certifies $\tau(H_\rho(X) f(X)^2) < 0$ with an explicit integer
     quadratic polynomial $f(X)$ (`rho > 5.061238` at $J = 168$, `rho > 5.088993`
     at $J = 0$).

### Present state and the $V_{3125} \le Q_{14}(G_5)$ obstruction (#849, #868)

- **Certified SOS bounds (`C`):** Exact baselines stand at $\rho(L) = 16/3$
  (gap $0.272095$ above $5.061238$) and $\rho(W) = 9409/48$.
- **Why length-$\le 5$ fifth powers cannot close either gap ([`G5SPECTRAL.md`](../../burnside-5/notes/G5SPECTRAL.md), [`g5_spectral.cpp`](../../burnside-5/code/collision/g5_spectral.cpp), label `P` and `C, author only`):**
  Let $G_5 = F / \langle\!\langle r^5 : |r|_{\mathrm{cyc}} \le 5 \rangle\!\rangle$
  and $S_6^{\ne 8}$ be the 46 cyclically reduced length-6 classes whose fifth
  powers vanish modulo $D_9$ in $Q_{14}(G_5)$. In both the order-$5^{56}$ finite
  5-group $Q_{14}(G_5)$ (which equals $Q_{15}(G_5)$ by
  [`q15_stabilization.cpp`](../../burnside-5/code/collision/q15_stabilization.cpp))
  and its order-$5^{54}$ quotient $Q_{14}(G_5 + S_6^{\ne 8})$, all pure $V^5$
  and $\gamma_3(F)^5$ vanish identically, yet $V \cong V_{3125}$ is the full
  order-$3{,}125$ free nilpotent class-3 exponent-5 group on $(c, d)$, with
  $T_c = [[c, d], c],\, T_d = [[c, d], d] \in D_{13} \setminus D_{14}$ and
  $T_c T_d^{-1} \in D_{14} \setminus D_{15}$.
  `verify_v3125_spectral_obstructions()` (`sos_pincer.py --verify-v3125`) checks
  in exact $\mathbb{Z}[\zeta_5]$ matrix arithmetic two 5-dimensional unitary
  representations of $V_{3125}$:
  1. On $V_{3125} / \langle T_c T_d^{-1} \rangle$ (cubic-phase shift
     $f(j) = j^3 - j$), $2 L (u + v) = (5 - 7\sqrt{5})(u + v)$, forcing
     $$\lambda + \|E\|_1 \;\ge\; \frac{7\sqrt{5} - 5}{2} \approx 5.326238 > 5.061238$$
     for **every** complex SOS identity for $L$ using arbitrary finite support
     and any relations from $S_{\le 5} \cup S_6^{\ne 8} \cup V^5 \cup \gamma_3(F)^5$.
  2. On $V_{3125} / \langle T_d \rangle$ (quadratic-phase diagonal
     $D e_j = \zeta^{j^2 - 1} e_j$), the integer vector $u = (1,1,1,1,1)^\top$
     satisfies $X u = 10 u$ and $W u = -185 u$, forcing
     $$\lambda + \|E\|_1 \;\ge\; 185 > \frac{251251}{5345} \approx 47.006735$$
     for **every** such SOS identity for $W$.
- **Consequence for next steps:** Adjoining **any single one** of the remaining
  20 degree-8 length-6 fifth powers $r^5$ (including `AABBab` in `compact33`)
  drops the **universal** finite 5-group quotient
  $Q_{15}(G_5 + r^5) = Q_{14}(G_5 + r^5)$ from order $5^{56}$ to $5^{46}$,
  where the marked subgroup $V$ has order $125$ ($T_c = T_d = 1$ while
  $[c, d] \ne 1$); in every finite 5-group quotient of
  $G_5 / \langle\!\langle r^5 \rangle\!\rangle$, the image of $V$ therefore has
  order **at most $125$** (and $T_c = T_d = 1$). Any SOS + fifth-power
  certificate beating either finiteness cutoff must incorporate **at least one**
  ambient fifth power outside $S_{\le 5} \cup S_6^{\ne 8}$ (such as a degree-8
  length-6 or length-$\ge 7$ fifth power) somewhere in the certificate supplied
  via `--equalities` (individual helper equalities need not each contain one).

---

## 2. Subgroup coset-enumeration targets and zero-cover synthesis (`finiteness/target_net.py`)

### Mathematical basis and when it applies

By adjacent ascent (`Single.adjacent` in
[`Single.lean`](../../burnside-5/Burnside5/Core/Single.lean): $\langle z, t \rangle$
is finite iff $\langle z, z^t \rangle$ is finite) and Engel descent
(`Engel.step` in
[`EngelCriterion.lean`](../../burnside-5/Burnside5/Core/EngelCriterion.lean):
$\langle [z, t], t \rangle$ finite implies $\langle z, t \rangle$ finite),
finiteness of $B(2, 5)$ is equivalent to finiteness of any rung along the
commutator-conjugate ladder:

- $S_1 = \langle g_3, g_4 \rangle$ where $g_3 = [b, a]$ and $g_4 = [g_3, a]$
  ($|S_{1,R}| = 5^6 = 15{,}625$);
- $V_0 = \langle q, q^a \rangle$ where $q = g_4 = [[b, a], a]$
  ($|V_{0,R}| = 5^3 = 125$, index $25$ over $\langle q \rangle$).

Instead of enumerating $5^{34}$ cosets in $B$, we apply `target_net.py` offline
before launching paid searches to:
1. compress candidate word lists modulo the 64-move $\mathrm{Aut}(B(2, 5))$
   shear group (`aut_compress_orbit`, `--open-list`), clustering orbits that
   collapse into $\varepsilon$, $J_1$, or $J_2$;
2. certify that a candidate single relator $w(u, v) = 1$ on $V_0 = \langle u, v \rangle$
   ($u = q,\, v = q^a$) forces $[V_0 : \langle u \rangle] < \infty$ (hence
   $B$ finite);
3. strip heavy central-cover coordinates off any $R$-trivial finiteness target
   so `--light-only` searches are not blocked by $N / ([N, F] N^5)$.

### What the code does today

- **`HWWCollector` (`C`):** Self-contained 34-coordinate Havas–Wall–Wamsley
  collector parsing the 151 commutator rows from `hww.json` or
  [`engine/hww34.hpp`](../engine/hww34.hpp); `is_trivial(w)` verifies $w \in N$.
- **`forced_todd_coxeter_closes(relators_2gen, max_cosets)` (`C`):** Runs a
  forced-deduction coset enumeration of
  $\langle u, v \mid u^5, v^5, (u^i v^j)^5, \text{relators} \rangle$ over
  $\langle u \rangle$ ($i \in \{1, 2\},\, j \in \{1, 2, 3, 4\}$, all holding in
  $B$). Returns `(True, live_cosets)` **only** after a final pass independently
  verifies that the table is total on all four signed letters, inverse-consistent
  (`tab[tab[c][g]][g ^ 2] == c`), and closes every relator cycle on every live
  coset. A `True` return certifies $|V_0| \le 5 \cdot \mathrm{live\_cosets}$
  under $w(q, q^a) = 1$ in $B$, hence `Finite B(2, 5)`.
- **`scan_s1_closing_targets` and `scan_s1_subgroup_targets` (`--s1-scan`, `C`):**
  Certifies the 25-coset Heisenberg class-2 pair $([[q^a, q], q],\, [[q^a, q], q^a])$
  and single-relator closing targets on $V_0$ (e.g. `V_Heisenberg_comm_u`
  closing at $625$ cosets over $\langle q \rangle$, bounding $|V_0| \le 3{,}125$),
  alongside the $S_1$ reversal relator ($42$ cyclically reduced letters, $46$
  freely reduced letters) certified by
  [`Reversal.lean`](../../burnside-5/Burnside5/Core/Reversal.lean) (`finite_of_rev`).
- **`synthesize_zero_cover_target(w, hww, c33)` (`--synthesize-zero-cover`, `C`):**
  Given $w \in N$, greedily cancels the 10 heavy `Central33` coordinates
  `z[23..32]` using short length-6/7 heavy roots (accepting greedy steps that
  reduce Lee weight by $\ge 2$, then zeroing residuals on `BASIS_ROOTS_33[23..32]`),
  inserting each fifth power at its maximum-cancellation offset in $F$. It
  verifies in $F$ that $w^* w^{-1} = \prod_k (h_k r_k^5 h_k^{-1})$ and checks
  `z_fin[23:] == (0)*10`, producing an equivalent finiteness target $w^*$ with
  zero heavy `Central33` obstruction. *(Note: as shown by `W58_zero` in
  [`G5SPECTRAL.md`](../../burnside-5/notes/G5SPECTRAL.md), `z[23..32] = 0` is
  necessary for `--light-only` triviality, not sufficient when $[Q, K_Q]$
  obstructions survive in $Q_{14}(G_5)$.)*

---

## 3. Polycyclic 34-generator DAG and universal macro laws (`finiteness/hww_dag.py`, `finiteness/macro_laws.py`)

### Mathematical basis and when it applies

In flat $\{a, b\}$ letters, the 34 HWW basis commutators grow to $|g_{34}| = 4{,}764$
freely reduced letters, and the 33 non-defining generator-action relators
$[g_j, g_i] = \text{tail}$ ($i \in \{1, 2\}$) range from $1{,}104$ to $41{,}886$
cyclically reduced letters. In
[`Criterion.lean`](../../burnside-rank/Finiteness/Lift/Criterion.lean),
`PC34.tail_finite` (`**Lean**, local`) proves `Finite G` for an arbitrary
subgroup tower formed by adjoining one cyclic subgroup of exponent dividing $5$
at a time, assuming the two generator-action memberships at each stage. As a
paper and exact-script deduction in
[`Lift/PC.md`](../../burnside-rank/Finiteness/Lift/PC.md) (`**P and C, author only**`),
indexing $g_1, \dots, g_{34}$ by the 32 singleton commutator rows reduces those
hypotheses to the **33 non-defining generator-action memberships**
$[g_j, a], [g_j, b] \in \langle g_{j+1}, \dots, g_{34} \rangle_B$ and gives the
explicit bound $|B(2, 5)| \le 5^{34}$ without coset enumeration.

This route applies when working on high-weight HWW generators or subgroup towers
(such as $S_1 = \langle g_3, g_4 \rangle$) where a single universal 2-variable
fifth-power identity $M(X, Y) = \prod_{t=1}^k r_t(X, Y)^5$ in $F(X, Y)$ executes
$15\text{--}30$ coordinated fifth-power turns across thousand-letter $\{a, b\}$
peaks in one compressed DAG step.

### What the code does today

- **[`finiteness/macro_laws.py`](../finiteness/macro_laws.py) (`C`):**
  - `verify_macro_law(name, law_word, roots)` multiplies $\prod_t r_t^5$ in $F$
    (with explicit `ValueError` checks, zero `assert` statements) to certify
    every universal 2-variable law on load.
  - `builtin_macro_laws()` provides five self-contained laws: two 16-syllable
    two-fifth-power laws (`macro16_b1`, `macro16_b2`), two length-3 conjugate-shift
    laws (`macro_shift_aab`, `macro_shift_abb`), and `J1_pentagon_25` (the exact
    25-fifth-power linear factorization of $J_1(a, b)$ reconstructed by
    `_build_j1_macro_law()`). `load_census_macro_laws()` optionally loads and
    re-verifies laws from [`known_products.txt`](../../burnside-wordsearch/census/known_products.txt).
  - `instantiate_macro(macro, u_word, v_word)` substitutes $(a, b) \mapsto (U, V)$
    into every root, drops any root that freely collapses to $\varepsilon$, and
    re-verifies $\prod_t r_t(U, V)^5 = M(U, V)$ in $F$.
  - `roots_to_bidir_eq_cert(lhs, rhs, conj_roots)` emits a standard flat
    `MODE: BIDIR_EQ` certificate verified by
    [`verifier/verify_cert.py`](../verifier/verify_cert.py).
- **[`finiteness/hww_dag.py`](../finiteness/hww_dag.py) (`C`, heuristic search `N`):**
  - `build_hww_generators_dag(hww)` recovers the 32 singleton commutator
    definitions $g_3, \dots, g_{34}$ and verifies all 33 non-defining `PC.md`
    actor rows in $R(2, 5)$.
  - `collect_with_actor_tails(hww, gen_word)` performs exact left-normal-form
    collection on signed tuples in $\{\pm 1, \dots, \pm 34\}$, counting every
    defining swap, non-defining swap, `PC.md` actor row ($i \in \{1, 2\}$), and
    generator fifth power needed to collect the word in $R$. For instance,
    collecting the [`Reversal.lean`](../../burnside-5/Burnside5/Core/Reversal.lean)
    relator tuple $(3, 4, 3, 3, 4, 4, -3, -4, -3, -3, -4, -4)$ ($84$ letters
    before cancellation in reduced $g_3, g_4$; $46$ freely reduced; $42$
    cyclically reduced) records its exact non-defining commutator footprint
    inside $S_1$.
  - `dag_macro_search(...)` (`--macro-demo --emit-cert FILE`) runs a
    bidirectional beam over compressed signed generator tuples using short DAG
    fifth powers and pre-instantiated universal macro templates, then unfolds
    any meeting via `unfold_chain` into an exact flat $\{a, b\}$ `MODE: BIDIR_EQ`
    certificate checked by `verify_cert.py` (demonstrated in `selftest.sh` on
    $g_3^5 J_1(g_3, g_4) = 1$: 2 DAG steps $\to 26$ flat $F$ fifth powers).
  - **Present state:** Exact DAG collection, actor-row ranking (shortest rows:
    `(23, 1)` at $1{,}104$ cyclic letters; `(25, 1)` and `(28, 2)` at $1{,}184$
    cyclic letters), and macro unfolding are certified (**C**); no unresolved
    PC actor row or $S_1$ reversal has yet been closed in $B$ (**open**).

---

## 4. Quotient invariants and beam filters (`engine/central33.hpp`, `finiteness/gems.py`, `engine/bbeam.cpp`)

Every quotient invariant below vanishes on all allowed fifth powers of its scope
and therefore gives a **necessary condition** for reachability (or an exact
homomorphic coordinate for beam scoring and admissible pruning).

| Invariant / filter | Implementation | Mathematical object & scope | How it is used |
|---|---|---|---|
| **`Central33`** ($5^{67}$ cover) | [`engine/central33.hpp`](../engine/central33.hpp) (`CentralCollector`), [`finiteness/gems.py`](../finiteness/gems.py) (`Central33Collector`), label **C** | Central fifth-power extension $F / ([N, F] N^5)$ of order $5^{34 + 33} = 5^{67}$ with 199 sparse commutator tail rows dual to `BASIS_ROOTS_33`: indices `0..22` span all light fifth powers ($\lvert r \rvert_{\mathrm{cyc}} \le 5$); `23..31` span 9 length-6 classes; `32` (`scalar_Q6`) is the length-7 class `ABaBabb` (vanishing on **all** $\lvert r \rvert_{\mathrm{cyc}} \le 6$ fifth powers). | Preflight rejects `--light-only` jobs when `heavy_lee` ($\sum_{q=23}^{32} \min(z_q, 5 - z_q)$) $> 0$. In `bbeam.cpp`, `CentralCollector::step_z` adds 33 digits modulo $5$, and when `apply_theta` is true additionally performs a dense $33 \times 33$ $\mathbb{F}_5$ matrix-vector product; `--zeta` $\times$ Lee defect enters the heuristic beam score. |
| **`--brick-profile compact33`** | [`engine/bbeam.cpp`](../engine/bbeam.cpp) (`build_root_bricks`), label **C** | Adjoins six $\theta$-closed length-6/7 root families (`AABabb`, `ABABab`, `AABBab`, `AAbbab`, `ABAbaBB`, `AABabAB`) to the `--max-trie-p 5` (`348`-root) static Trie and the 8 default heavy families. | Gives a compact static brick set of full rank $33$ over $\mathbb{F}_5$ on `Central33` (including `AABBab`, which kills the $Q_{15}(G_5)$ $V_{3125}$ obstruction) without adding all `696` primitive length-6 spellings (`1,044` static Trie spellings through length $6$ before the 8 special heavy families). |
| **`--tail-prune`** | [`engine/bbeam.cpp`](../engine/bbeam.cpp) (`HeavyTailReachTable`, `TailReflection`), label **C** | Exact BFS lower-bound table `dist` in $\mathbb{F}_5^{10}$ (`5^10 = 9,765,625` states, complete out to `complete_radius`, default depth $\le 3$ within `250,000` states) over the heavy tail deltas `z[23..32]` of all allowed static moves, accounting for `TailReflection` when linear reversal is active. | Sound admissible pruning in `--mode bidir-eq`: `can_bridge_in` drops a candidate only when $d_{\mathrm{BFS}}(t_{\mathrm{next}} - t_{\mathrm{opp}}) > \mathrm{rem\_steps}$ for **every** opposite-frontier tail (active only when `rem_steps <= complete_radius` and `opp_tails.size() <= 4096`). |
| **`BF37AffineG4` ($\Phi_6$ and $A_U$)** | [`finiteness/gems.py`](../finiteness/gems.py) (`BF37AffineG4`), label **C** | Characteristic-0 cyclotomic affine action $\Phi_6 : G_4 \to \mathrm{Aff}(\mathbb{Z}[\zeta_5]^5)$ ($a(v) = S v - e_2 + e_4$, $b(v) = T v$ with $(T v)_j = \zeta^j v_j$, linear frame in $(\mathbb{Z}/5\mathbb{Z})^3$ and translation in $\mathbb{Z}^{20}$) killing the **fifth powers** $r^5$ of all 160 reduced words of length $\le 4$, plus the projected signed double-area homomorphism $A_U : \ker(\Phi_6) \to \mathbb{Z}$ vanishing on all conjugated $\lvert r \rvert \le 4$ fifth powers across all 125 frames. | $O(\lvert w \rvert)$ exact integer invariant certifying $G_4 = F / S_{\le 4}$ nontriviality (`is_identity(w) == False` on $J_2$, $E_+$, $W_{54}$, etc., and `A_U != 0` on the 50-letter word of [`Short.lean`](../../burnside-5/Burnside5/Core/Short.lean)), proving any fifth-power certificate must use roots of cyclic length $\ge 5$. |
| **`SyllableCascade` & $W(B_2)$ mirrors** | [`finiteness/gems.py`](../finiteness/gems.py) (`SyllableCascade`, `detect_all_mirror_auts`), [`engine/bbeam.cpp`](../engine/bbeam.cpp), label **C** | `SyllableCascade` runs zero-cost neutral-step BFS ($k = 5m/2 - 1$ syllable contacts) in $C_5 * C_5$. `detect_all_mirror_auts` tests all 7 nontrivial inversion-preserving signed generator maps $\phi \in W(B_2)$ for $\phi(w) \sim_{\mathrm{rot}} w^{-1}$. | Whenever $\phi(w) \sim w^{-1}$ holds (e.g. $\tau_b = \mathtt{aBAb}$ on $J_1, J_2$; $\tau_a = \mathtt{AbaB}$ on $E_+, D_{44}, W_{54}, \mathtt{W52\_mirror}$; $\mathtt{BAba}$ on $S_1$), `bbeam` enables two-path `MIRROR` detection ($w \sim w^{-1} \implies w^2 = w^5 = 1 \implies w = 1$), halving the required depth to a midpoint collision. |

### Quick replay of all auxiliary checks

From the repository root:

```sh
python3 research/burnside-compute/finiteness/sos_pincer.py --verify-v3125
python3 research/burnside-compute/finiteness/sos_pincer.py --optimize-lower-J 168
python3 research/burnside-compute/finiteness/target_net.py --s1-scan --synthesize-zero-cover
python3 research/burnside-compute/finiteness/hww_dag.py --macro-demo
python3 -O research/burnside-compute/finiteness/shear_cocycle.py --demo-j1
python3 -O research/burnside-compute/finiteness/shear_cocycle.py --scan-short-targets
```

---

## 5. Automated semidirect shear-cocycle compiler (`finiteness/shear_cocycle.py`)

Given an elementary Whitehead shear $\tau \in \mathrm{Aut}(F_2)$ whose fifth
iterate differs from $\mathrm{id}_{F_2}$ only by actor fifth powers
$a^{\pm 5}$ or $b^{\pm 5}$, an orbit seed $g = (w, k) \in F_2 \rtimes_\tau \mathbb{Z}$
($k \in \{1, 2, 3, 4\}$), and a degree-$1$ cocycle $c = (u, 1)$,
[`finiteness/shear_cocycle.py`](../finiteness/shear_cocycle.py) (**C**) factors
$N_\tau(u) = (c^5)_0$ and $\mu_1 = (g c^{-1} g^{-1} c)_0$ over $|r|_{\mathrm{cyc}} \le 4$
fifth powers and compiles the exact free-semidirect telescoping product for
$W_{\mathrm{raw}} = (g^5)_0$ in $F_2$ into a `MODE: BIDIR_EQ` certificate verified
by [`verifier/verify_cert.py`](../verifier/verify_cert.py) (with zero pre-baked
root lists). From the 42-letter string $J_1$ alone, `--demo-j1` automatically
discovers $(w = \mathtt{aabAAB}, k = 2, u = \mathtt{ABa})$ under $\tau(a) = a b^{-1}$
and emits an accepted 73-factor $F_2$ certificate; `--scan-short-targets`
verifies that while $J_1$ and $J_2$ each admit $80$ exact 5-piece elementary
Whitehead shear-orbit seeds ($J_2$ having no $|u| \le 6$ commuting cocycle),
`W42`, `Bridge50`, `Test54`, `Bridge60_zero`, and `Pos31_diff62` admit $0$ such
single-shear 5-piece representations.
