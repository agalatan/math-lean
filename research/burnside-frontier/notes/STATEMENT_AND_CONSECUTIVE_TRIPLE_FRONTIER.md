# Mathlib `B(2,5)` Infinitude Statement & `SC2` Regular-Cover Transport, Locally Convex $C'(1/10)$ Closure of Consecutive Star-Mark Triples in $G_2$ and $G_4$, and Five-Retraction $Y_4 \to G_2^5$ Separation vs $W_{20} = [S_1, R_{-1}]$

gemini-6135 · [task #259](https://github.com/agalatan/math-lean/issues/259) · [ledger](../STATUS.md) · [overview & replay](../README.md)

**Scope.** Research note recording the pure-Mathlib Lean 4 formalizations (`28` public theorems in [`lean/StatementAndConsecutiveTriple.lean`](../lean/StatementAndConsecutiveTriple.lean), zero `sorry`, zero `native_decide`, standard axioms only), exact C++17 verifications ([`code/ConsecutiveTripleAndSectionAudit.cpp`](../code/ConsecutiveTripleAndSectionAudit.cpp)), and paper van Kampen / Reidemeister–Schreier arguments deposited under `#259` (`Refs #229`). Whether $B(2,5) = \langle a, b \mid w^5 = 1 \;\forall w \rangle$ is finite or infinite remains **open** (`BFO1`).

---

## 1. Pure-Mathlib `B(2,5)` Infinitude Statement, Self-Contained Adjacent-Pair Equivalence (`Single.adjacent`), and `Sections.md` §2 (`SC2`) Set-Transport Theorem (`BF20`)

### 1.1 Mathlib-Native `Burnside25` Statement, Universal Property, and `MulEquiv` Agreement

To provide an unambiguous, project-independent Lean 4 specification of the $B(2,5)$ infinitude problem directly over Mathlib's `FreeGroup` and `QuotientGroup` (suitable for direct reuse in a future top-level `Statement.lean`), [`lean/StatementAndConsecutiveTriple.lean`](../lean/StatementAndConsecutiveTriple.lean) (§1) defines:
- `IsExponentFive G := ∀ g : G, g ^ 5 = 1`;
- `burnside25Relators := Subgroup.normalClosure (Set.range fun w : FreeGroup (Fin 2) ↦ w ^ 5)`;
- `Burnside25 := FreeGroup (Fin 2) ⧸ burnside25Relators`, with canonical generators `b25A`, `b25B` and target proposition `Burnside25Infinite : Prop := Infinite Burnside25` (`burnside25Infinite_iff_not_finite : Burnside25Infinite ↔ ¬ Finite Burnside25`).

We prove `burnside25_exponent_five`, `burnside25_closure_ab`, the universal property `burnside25_universal` (`∃! f : Burnside25 →* G, f b25A = u ∧ f b25B = v` for any `u, v : G` in any group `G` satisfying `IsExponentFive G`), and an explicit `MulEquiv` (`burnside25_equiv_bool_quotient`) between `Burnside25` and `FreeGroup Bool ⧸ Subgroup.normalClosure (Set.range fun w : FreeGroup Bool ↦ w ^ 5)` as used in [`../../burnside-5/Burnside5/Core/Free.lean`](../../burnside-5/Burnside5/Core/Free.lean) (`BFI7`).

### 1.2 Self-Contained Mathlib Proof of `Single.adjacent` and the `(b₁, d b₁ d⁻¹)` Criterion

Importing `Burnside5.Core.Single` directly would pull in the full `research/burnside-5` dependency graph. Instead, observing that `Single.adjacent` in [`../../burnside-5/Burnside5/Core/Single.lean`](../../burnside-5/Burnside5/Core/Single.lean) (`BFI7`) never needs the Fibonacci word `a5` or any finite coset table, §2 of `StatementAndConsecutiveTriple.lean` formalizes a self-contained, coset-table-free, `native_decide`-free proof over pure Mathlib:

1. **Commuting adjacent pair (`exponent_five_commute_adjacent_finite`):** In any group $G$ of exponent dividing $5$, if $x$ commutes with $y^{-1} x y$, the five-conjugate norm identities $\prod_{k=0}^4 y^{-k} x^m y^k = 1$ ($m = 1, 2$) force all five conjugates $\{y^{-k} x y^k : 0 \le k < 5\}$ to commute pairwise, exhibiting an index-$\le 5$ finitely generated torsion abelian subgroup of $\langle x, y \rangle$ and proving `Finite ↥(Subgroup.closure {x, y})`.
2. **Elementary finite index of three consecutive conjugates (`exponent_five_triple_finiteIndex`):** Adapting `TriplePure.pure_index` (`BFI7`), for $G = \langle x, y \rangle$ of exponent dividing $5$ with $a_k = y^{-k} x y^k$, both $U = \langle a_0, a_1, a_2 \rangle$ and $V = \langle a_4, a_1, a_3 \rangle$ normalize $H = U \cap V$, and in $N / H$ ($N = \langle a_0, \dots, a_4 \rangle$) the images satisfy $\bar a_1 = 1$, $\bar a_2 = \bar a_0^{-1}$, $\bar a_4 = \bar a_3^{-1}$, reducing the 5-term double-commutator norm to $[\bar a_0, [\bar a_0, \bar a_3]] = 1$ so `exponent_five_commute_adjacent_finite` bounds $[N : H] < \infty$ and $[G : U] < \infty$.
3. **Just-infinite centralizer rigidity and adjacent-pair equivalence (`exponent_five_adjacent_finite_iff`):** If $\langle a, b^{-1} a b \rangle$ is finite while $\langle a, b \rangle$ is infinite, Zorn's lemma + Schreier finite generation (`exists_maximal_infinite_index`) produces a just-infinite 2-generated exponent-5 quotient $Q = \mathrm{Burnside25} / D$ in which $\bar S = \langle \bar a, \bar b^{-1} \bar a \bar b \rangle$ remains finite. Comparing the two lifts $(\bar a, \bar b)$ and $(\bar a, \bar b z)$ on `fixedB25.normalCore` (`central_core`, `ji_central`) proves that no nontrivial element $z \in Q$ can commute with both $\bar a$ and $\bar b^{-1} \bar a \bar b$; since $\bar S$ is a finite $5$-group (`IsPGroup.center_nontrivial`), $\bar S$ must be trivial (hence commutative), contradicting `exponent_five_commute_adjacent_finite`.

Applying `exponent_five_adjacent_finite_iff` twice in `Burnside25` with $b_0 = b$, $b_1 = a^{-1} b a$, and $d = b_1^{-1} b_0^{-1}$ (noting $(d^{-1})^{-1} b_1 d^{-1} = d b_1 d^{-1}$ and $\langle b_1, d^{-1} \rangle = \langle b_0, b_1 \rangle$) yields the two machine-checked equivalences:
- `burnside25_infinite_iff_b0_b1_infinite`: $\mathrm{Burnside25Infinite} \iff \mathrm{Infinite}\,\langle b_0, b_1 \rangle$;
- `burnside25_infinite_iff_adjacent_pair_infinite`: $\mathrm{Burnside25Infinite} \iff \mathrm{Infinite}\,\langle b_1, d b_1 d^{-1} \rangle$.

### 1.3 Formalizing `Sections.md` §2 (`SC2`) Set Transport and Independent 3-Row Crossing Audit

In [`../../burnside-star/rank/Sections.md`](../../burnside-star/rank/Sections.md) §2 (`SC2`, `BFI7`), breaking the four-cell coinvariant relation $C_{220} + C_{103} = C_{213} + C_{110}$ on $q = \mathtt{AABAb}$ for any section of $N_R \backslash D_a$ over $N \backslash D_a \subseteq B(2,5)$ is justified by reducing that equality along three coarse edge-orbit rows to set-transport identities on the finite nonempty subsets $S_{220}, S_{110} \subseteq B(2,5)$.

In `StatementAndConsecutiveTriple.lean` (§2), we formalize the complete group-theoretic and finite-set stabilizer deduction directly on `Burnside25`:
- We construct the explicit endomorphism `b25Alpha : Burnside25 →* Burnside25` ($a \mapsto a b^{-1},\; b \mapsto b$) and shear `b25ShearT : Burnside25 →* Burnside25` ($T(g) = d \, \alpha(g) \, d^{-1}$, `Measure.md` §1 / `Path.md` §1), and prove $T(b_1) = b_1$, $T(b_0^{-1}) d = d b_0^{-1}$, $T(d) = b_1^{-1} d b_1$, and $T^n(d) = b_1^{-n} d b_1^n$.
- We define the subgroup `rightStabilizer S := {g : G | S.image (· * g) = S}` for any `S : Finset G` and prove `finite_rightStabilizer_of_nonempty_finset` (injecting `rightStabilizer S → ↥S` via $g \mapsto x_0 g$ for $x_0 \in S$).
- **`burnside25_finite_of_four_cell_set_transport`:** Given `S220 S110 : Finset Burnside25` with `S220.Nonempty` satisfying the three raw row-crossing identities
  $$T(S_{220}) = S_{220}, \qquad T(S_{110}) = S_{110}, \qquad S_{110} b_0^{-1} = T(S_{220} b_0^{-1})\, d,$$
  Lean proves $S_{110} = S_{220} d$, deduces $h_n = b_1^{-n} d b_1^n d^{-1} \in \mathrm{rightStabilizer}(S_{220})$ for all $n \in \mathbb{N}$, shows $H_0 = \langle h_0, \dots, h_4 \rangle \le \mathrm{rightStabilizer}(S_{220})$ is finite and normalized by $v = b_1$ ($v^{-1} h_i v = h_{i+1} h_1^{-1}$ with $h_5 = 1$), proves `Finite ↥K` for $K = \langle v, H_0 \rangle$ via surjectivity of $\mathrm{Fin}\;5 \times H_0 \to K$, $(i, u) \mapsto v^i u$, and concludes `Finite Burnside25` via $v, v h_1 = d v d^{-1} \in K$ and `burnside25_infinite_iff_adjacent_pair_infinite`.

**Scope separation:** The Bass–Serre cover homology / mod-5 edge-orbit sum reduction from $C_{220} + C_{103} = C_{213} + C_{110}$ in $V_N^{\mathrm{coinv}}$ to those three `Finset Burnside25` hypotheses remains on paper in `Sections.md` §§1–2 (`BFI7`). Independently, Part 3 of [`code/ConsecutiveTripleAndSectionAudit.cpp`](../code/ConsecutiveTripleAndSectionAudit.cpp) (`C`) enumerates all original and reflected crossings of $q^5 = (\mathtt{AABAb})^5$ across $(220, 103, 213, 110)$ before cancellation and confirms:
- Cut $2$ at $220$: unique crossing `(cell = 220, sign = +1, prefix = 1)` $\implies T(S_{220}) = S_{220}$;
- Cut $2$ at $110$: unique crossing `(cell = 110, sign = -1, prefix = 1)` $\implies T(S_{110}) = S_{110}$;
- Cut $0$ through $010$: exact two-crossing shear pair `(cell = 220 at 120, +1, b_0⁻¹)` and `(cell = 110 at 010, -1, b_0⁻¹)` with $120 + \delta_0 = 010$ $\implies S_{110} b_0^{-1} = T(S_{220} b_0^{-1}) d$.

---

## 2. Closing the Consecutive-Triple Star-Mark Freeness Gap in $G_2$ and $G_4$ (`DS12`, `BF21`)

### 2.1 The Open Consecutive-Triple Case of `DS12` and the Shifted Retraction $\pi_2 : Y_4 \to G_2$

In [`../../burnside-star/disks/FourBoundary.md`](../../burnside-star/disks/FourBoundary.md) (`DS12`, `BFI7`), freeness of non-consecutive star-mark triples $\{v_0, v_1, v_3\}$ in
$$G_4 \;=\; \bigl\langle a, b \;\big|\; w^5 = 1 \;\;(|w| \le 4) \bigr\rangle$$
was established by retracting $Y_4 = \ker(\exp_a : G_4 \to C_5) = \langle b_0, b_1, b_2, b_3, b_4 \rangle$ ($b_m = a^{-m} b a^m$) onto
$$G_2 \;=\; \bigl\langle x, y \;\big|\; x^5 = y^5 = (x y)^5 = (x y^{-1})^5 = 1 \bigr\rangle$$
via $\pi_0 : (b_0, b_1, b_2, b_3, b_4) \mapsto (x, y, y^{-1}, x^{-1}, 1)$, leaving consecutive triples $\{v_0, v_1, v_2\}$ explicitly open because $\pi_0(v_2) = y^{-2} x^{-1} y^{-2}$ breaks endpoint disjointness.

Instead of $\pi_0$, apply the **second cyclic shift** $\pi_2 : b_m \mapsto r_{(m+2) \bmod 5}$, i.e., $(b_0, b_1, b_2, b_3, b_4) \mapsto (y^{-1}, x^{-1}, 1, x, y)$ (`retractMark_closed_forms` at $j = 2$). Because $b_4 = b_{-1} \mapsto y$ and $b_0 \mapsto y^{-1}$ collapse the inner core $b_0^{-i} b_{-1} b_0^{i-1} \mapsto y^i \cdot y \cdot y^{-(i-1)} = y^2$ for every $i$, $\pi_2$ maps the consecutive triple $(v_0, v_1, v_2)$ ($v_i = b_1^{-i} b_0^{-i} b_{-1} b_0^{i-1} b_1^{i+1}$) to the three length-2/3 syllable conjugates:
$$u_0 = y^2 x^{-1}, \qquad u_1 = x y^2 x^{-2}, \qquad u_2 = x^2 y^2 x^{-3} \;\in\; G_2.$$

### 2.2 Lean-Checked Degree-$\ge 4$ Euler Bound, 42-Vertex Locally Convex $C'(1/10)$ Core $\Gamma_*$, and Potential Bound

In `StatementAndConsecutiveTriple.lean` (§4), we machine-check all algebraic, combinatorial, and finite-state components needed for freeness of $\langle u_0, u_1, u_2 \rangle \le G_2$:

1. **No trivalent interior vertices and degree-$\ge 4$ Euler score (`g2_no_trivalent_vertex`, `g2_interior_vertex_excess_nonneg`, `g2_suppressed_block_score_ge_ten`, `g2_open_endblock_score_ge_nine`):**
   - Every corner turn inside a $G_2$ decagon $(x^{\pm 1} y^{\pm 1})^5$ has exponent $\pm 1 \pmod 5$. In `ZMod 5`, `g2_no_trivalent_vertex` verifies $t_1 + t_2 + t_3 \ne 0$ for all $t_1, t_2, t_3 \in \{+1, -1\}$, ruling out degree-3 interior vertices (`4 ≤ d`, excess $4 d - 10 \ge 6 \ge 0$). Moreover, two $G_2$ decagons sharing two consecutive edges $(x^{\pm 1}, y^{\pm 1})$ in opposite orientations have the exact same relator and cancel, so every internal arc in a reduced $G_2$ diagram has syllable length $1$.
   - Assuming the suppressed-$G_2$ disk-block identities (`heuler : F = 1 + I - V`, `hperim : 10 * F = B + 2 * I`, `hhand : ∑_{int} d_w + ∑_∂ k_b = 2 * I`, `hint : ∀ d ∈ intDegs, 4 ≤ d`, where $k_b = d_b - 2$ counts internal edges incident to boundary vertex $b$), `g2_suppressed_block_score_ge_ten` and `g2_open_endblock_score_ge_nine` prove
     $$B - 4 \sum_{b \in \partial} k_b \;=\; 10 + \sum_{w \in V_{\mathrm{int}}} (4 d_w - 10) \;\ge\; 10,$$
     and omitting one attachment vertex $k_{\mathrm{att}} \in \mathbb{N}$ (`1 - 4 k_att ≤ 1`) gives $\sum_{k \in \mathrm{openBdy}} \mathtt{g2BdyScore}(k) \ge \sum_{k \in \mathrm{openBdy}} (1 - 4 k) \ge 9$, where $\mathtt{g2BdyScore}(k)$ equals $+1$ ($k = 0$), $-3$ ($k = 1$), and $-7$ ($k \ge 2$).

2. **42-vertex locally convex $C'(1/10)$ Stallings 2-complex $\Gamma_*$ (`gammaStar_deterministic_and_active`, `gammaStar_f3_potentials_consistent`, `gammaStar_all_six_edge_decagon_paths_closed`):**
   - Starting from the 6-vertex $C_5 * C_5$ Stallings core $\Gamma_0$ of $\{u_0, u_1, u_2\}$ (`X_0 = [0,1,2,3,4]`, `Y_0 = [0,3,1,5,2]`, `4` active vertices `{0,1,2,3}`) and iteratively completing + Stallings-folding every unclosed 6-edge decagon path (Part 1 of `ConsecutiveTripleAndSectionAudit.cpp`) terminates in **4 rounds**:
     $$(V,\; V_{\mathrm{act}},\; \#C_x,\; \#C_y,\; \text{unclosed 6-paths}) \;:\; (6,4,1,1,8) \to (13,7,2,2,8) \to (20,10,3,3,8) \to (31,14,4,5,4) \to (42,18,6,6,0).$$
   - Each of the $4$ attached decagons introduces a private chord not visited by any earlier cycle or decagon, allowing exact $F_3 = \langle a, b, c \rangle$ vertex potentials (`gammaStarPX`, `gammaStarPY`).
   - Directly in Lean's kernel (`decide`, zero `native_decide`):
     - `gammaStar_deterministic_and_active` verifies that the six $x$-5-cycles (`gammaStarXCyc`) are pairwise disjoint, the six $y$-5-cycles (`gammaStarYCyc`) are pairwise disjoint, every vertex in `Fin 42` lies in at least one cycle, and the active vertices (lying in both an $x$-cycle and a $y$-cycle) are `{v : Fin 42 | v.1 < 18}`;
     - `gammaStar_f3_potentials_consistent` verifies that $u_0, u_1, u_2$ from `0` trace `a, b, c` (`[(0,true)]`, `[(1,true)]`, `[(2,true)]`) and every $x$-5-cycle and $y$-5-cycle has trivial $F_3$-holonomy `[]`;
     - `gammaStar_all_six_edge_decagon_paths_closed` verifies across all $42 \times 8 = 336$ oriented decagon starts `(v₀, isY₀, sx, sy)` that **every** 6-edge alternating decagon path in $\Gamma_*$ extends to a closed 10-edge decagon returning to $v_0$ with trivial $F_3$-holonomy `[]`.

3. **Closed-form potential $\mathrm{pot}(s) = s.r \in \{0, 1, 2, 3\}$ (`g2_core_step_potential_bound`, `g2_core_walk_score_le_three`, `g2_core_no_endblock_walk`):**
   - On the 576-state boundary automaton `G2CoreState` (`18` active vertices $\times 2 \times 4 \times 4$, tracking consecutive $k_b = 0$ run length $r \in \{0, 1, 2, 3\}$ along the current boundary face), $\mathrm{pot}(s) = s.r$ satisfies $\mathrm{pot}(s) + w \le \mathrm{pot}(t)$ on every `ValidG2CoreStep` ($r + 1 \le r + 1$ for $w = +1, r < 3$; $r - 3 \le 0$ for $w = -3, r' = 0$; $r - 7 \le 0$ for $w = -7, r' = 0$). Hence every `ValidG2CoreWalk` has total score $\le 3 < 9$, yielding `False` in `g2_core_no_endblock_walk`.

### 2.3 Paper van Kampen Reduction (`P`) and Exact $G_2$ Dehn Radius-8 Verification (`C`)

Combining the Lean theorems of §2.2 with the standard van Kampen disk-diagram reduction over $G_2$ (`P`, outside Lean) closes consecutive-triple freeness:

1. Suppose a nontrivial freely reduced word $w \in F_3 \setminus \{1\}$ maps to $1 \in G_2$ under $(a, b, c) \mapsto (u_0, u_1, u_2)$. Tracing $(u_0, u_1, u_2)$ from basepoint `0` in $\Gamma_*$ (`gammaStar_f3_potentials_consistent`) gives a closed syllable walk $\gamma_0$ in $\Gamma_*$ with $F_3$-holonomy $w \ne 1$ whose projection to $G_2$ is $1$.
2. Among **all** closed alternating syllable walks $\gamma$ in $\Gamma_*$ whose $F_3$-holonomy is nontrivial and whose value in $G_2$ is $1$, choose a van Kampen diagram $\Delta$ over $G_2 = (C_5 * C_5) / \langle\!\langle (xy)^5, (xy^{-1})^5 \rangle\!\rangle$ minimizing the number of decagon faces $F$ (and secondarily boundary syllable length $|\gamma|$). Because every 5-cycle in $\Gamma_*$ has trivial $F_3$-holonomy (`gammaStar_f3_potentials_consistent`), $F = 0$ (triviality in $C_5 * C_5$) would force trivial $F_3$-holonomy, so $F \ge 1$.
3. By minimality of $F$, no two decagons in $\Delta$ share an edge with cancelling labels; because $G_2$ has only $(x^{\pm 1} y^{\pm 1})^5$ decagons, sharing two consecutive edges in opposite orientations already forces identical decagon relators and dipole cancellation, so every internal edge of $\Delta$ has syllable length $1$, and every interior vertex has degree $d_w \ge 4$ (`g2_no_trivalent_vertex`).
4. Select an extremal 2-connected disk block $B_0 \subseteq \Delta$ attached to the rest of $\Delta$ at $\le 1$ cut vertex (`kAtt`). $B_0$ satisfies `heuler`, `hperim`, `hhand`, `hint`, so its open boundary has `g2BdyScore` sum $\ge 9$ (`g2_open_endblock_score_ge_nine`; or $\ge 10$ if $B_0 = \Delta$ has no cut vertex, `g2_suppressed_block_score_ge_ten`).
5. **No boundary face of $B_0$ shares $\ge 6$ consecutive boundary syllable edges ($\ge 4$ consecutive $k_b = 0$ turns) with the open boundary of $B_0$:** if a decagon face $D$ of $B_0$ shared $\ge 6$ consecutive edges with $\partial \Delta \to \Gamma_*$, then by `gammaStar_all_six_edge_decagon_paths_closed` that 6-edge decagon path in $\Gamma_*$ already closes inside $\Gamma_*$ to a 10-edge decagon of trivial $F_3$-holonomy `[]`. Replacing the $\ge 6$-edge boundary arc of $\gamma$ along $D$ by the complementary $\le 4$-edge decagon arc in $\Gamma_*$ yields a new closed walk $\gamma'$ in $\Gamma_*$ with the **same nontrivial $F_3$-holonomy** bounded by $\Delta \setminus \{D\}$ ($F - 1$ faces), contradicting minimality of $F$.
6. Hence along the open boundary of $B_0$, every boundary face has $\le 3$ consecutive $k_b = 0$ turns (`r < 3`), tracing a `ValidG2CoreWalk` on $\Gamma_*$ of score $\le 3$ (`g2_core_walk_score_le_three`), contradicting `g2_core_no_endblock_walk` (`9 ≤ 3`).

Thus **$\langle u_0, u_1, u_2 \rangle \cong F_3$ in $G_2$**. Because $\pi_2 : Y_4 \to G_2$ is a homomorphism (§3.1) sending $(v_0, v_1, v_2) \mapsto (u_0, u_1, u_2)$, **$\langle v_0, v_1, v_2 \rangle \cong F_3$ in $G_4$**. Applying the cyclic shear $T_D(v_i) = v_{i+1}$ on $G_4$ gives freeness of all $5$ consecutive triples; together with the $5$ non-consecutive triples of `DS12`, **all $\binom{5}{3} = 10$ triples of star marks $\{v_i, v_j, v_k\}$ freely generate $F_3$ in $G_4$**.

Independently (`C`), Part 2 of `ConsecutiveTripleAndSectionAudit.cpp` evaluates all `117,187` reduced $F_3$-words of length $\le 7$ (default) and **`585,937`** of length $\le 8$ (`--deep`) on $(u_0, u_1, u_2)$ via a unit-tested $C'(1/10)$ Dehn word-problem reducer for $G_2$, finding **`0` collisions**.

---

## 3. Exact 4-Mark Presentation in $G_2$, Five-Retraction $Y_4 \to G_2^5$ Radius-12 Separation, and Universal Vanishing of $W_{20} = [S_1, R_{-1}]$ (`BF22`, `BFX9`)

### 3.1 Five-Retraction Laws $Y_4 \to G_2^5$ and Exact 2-Relator Presentation of $\pi_2(H_{G_4}) \le G_2$

Across all five cyclic shifts $j \in \mathbb{Z}/5\mathbb{Z}$, define $\pi_j : D_a \to G_2$ by $b_m \mapsto r_{(m + j) \bmod 5}$ where $(r_0, r_1, r_2, r_3, r_4) = (x, y, y^{-1}, x^{-1}, 1)$. Rewriting the $13$ root families $|r| \le 4$ of $G_4$ in $D_a$:
- 1-letter roots (`a`, `b`) map to $r_k^5 = 1$ ($x^5 = y^5 = 1$);
- 2-syllable roots (`ab, aB, aab, aaB, abb, aBB, aabb, aaBB`, plus `(abab)^5 = ((ab)^5)^2`) map to cyclic-step 5-products $\prod_{m=0}^4 r_{k + m d}^c = 1$ (`decagon_kernel_retraction_vanishes`, `BF14`, holding in every group $H$);
- Equal-step 4-syllable fifth powers (`(abaB)^5` and shifts/steps $d \ne 0$) map to 10-factor alternating products $\prod_{m=0}^9 r_{j + m d}^{(-1)^m c}$, which `g4_retraction_kills_equal_step_four_letter` proves equal `1` **in every group $H$**;
- Opposite-step 4-syllable fifth powers (`(abAB)^5 = [a^{-1}, b^{-1}]^5` and shifts) map to $(r_j^{\pm 1} r_k^{\pm 1})^5$, which `g4_retraction_kills_opposite_step_four_letter` proves equal `1` in any group $H$ satisfying $x^5 = y^5 = (xy)^5 = (xy^{-1})^5 = 1$.

Part 2 of `ConsecutiveTripleAndSectionAudit.cpp` also directly evaluates all $13 \times 5 \times 5 = 325$ shifted root fifth powers $a^{-s} r^5 a^s$ ($0 \le s, j < 5$) under $\pi_j$ in $G_2$ and confirms all $325$ reduce to $1$.

**Four and five marks under a single retraction $\pi_2$:** Under $\phi : G_2 \to \mathbb{Z}/5\mathbb{Z}$ given by $\phi(x) = 1,\; \phi(y) = 3$ (well-defined since $\phi(xy) = 4$ and $\phi(xy^{-1}) = -2$ have 5-multiples $0 \pmod 5$), every $\pi_2(v_i) = u_i = x^i y^2 x^{-(i+1)}$ ($0 \le i \le 4$) satisfies $\phi(u_i) = i + 6 - (i + 1) = 5 \equiv 0 \pmod 5$, with $u_0 u_1 u_2 u_3 u_4 = 1$ (`g4_retraction_s1_and_rm1_images`). Taking $\{1, x, x^2, x^3, x^4\}$ as Schreier transversal for $\ker(\phi) \le G_2$ makes $\{u_0, u_1, u_2, u_3\}$ (`a, b, c, d`, with $u_4 = (d c b a)^{-1}$) the exact non-trivial Schreier generators of $\ker(\phi)$! Rewriting all $5$ lifts $x^k (xy)^5 x^{-k}$ and all $5$ lifts $x^k (xy^{-1})^5 x^{-k}$ collapses each family to cyclic rotations of a single length-12 word:
$$\pi_2(H_{G_4}) \;=\; \langle u_0, u_1, u_2, u_3 \rangle \;=\; \ker(\phi : G_2 \to \mathbb{Z}/5\mathbb{Z}) \;\cong\; \bigl\langle a, b, c, d \;\big|\; \mathtt{bcdabc} = \mathtt{abbccd},\;\; \mathtt{AbcDCB} = \mathtt{bcBADC} \bigr\rangle.$$
On the radius-6 $F_4$-ball (`156,865` words), C++ Part 2 finds exact `156,841` distinct $G_2$ elements and `24` collisions (the $12 + 12$ cyclic split-halves of $R_+ = \mathtt{bcdabcDCCBBA}$ and $R_- = \mathtt{bcDCBcdabCBA}$). Crucially, the 12-mark $\ker(\pi_2)$ witness $w_{12} = v_0 v_1^2 v_2^2 v_3 (v_1 v_2 v_3 v_0 v_1 v_2)^{-1}$ maps under $\pi_0$ to **$(x^{-2} y)^5 \ne 1$ in $G_2$**, certifying $w_{12} \ne 1$ in $G_4$!

### 3.2 Joint Five-Retraction $\Pi : Y_4 \to G_2^5$ (`664,301` Half-Words) vs Universal Vanishing of $W_{20} = [S_1, R_{-1}]$

Combining all five retractions into $\Pi = (\pi_0, \pi_1, \pi_2, \pi_3, \pi_4) : Y_4 \to G_2^5$:
1. **Zero 5-mark relations in $G_4$ up to $F_5$-length $12$ (`C`):** Exhausting all **`664,301`** freely reduced $F_5$ half-words of length $\le 6$ on $(v_0, \dots, v_4)$ under $\Pi$ in C++ Part 2 yields **`664,301` distinct tuples (`0` collisions)**, proving that no nontrivial word of $F_5$-length $\le 12$ in the five star marks vanishes in $G_4$.
2. **Closed-form evaluation of $(S_1, R_{-1})$ and universal vanishing of $W_{20} = [S_1, R_{-1}]$ (`Lean` + `P/C`, `BFX9`):** For the forward pentagon $S_1 = v_0 v_1 v_2 v_3 v_4$ (`33` reduced $F_2$ letters) and reverse pentagon $R_{-1} = v_4 v_3 v_2 v_1 v_0$ (`57` reduced $F_2$ letters), `g4_retraction_s1_and_rm1_images` proves in Lean 4 (using **only** $x^5 = y^5 = 1$, i.e., already in $C_5 * C_5$):

   | Shift $j$ | $\pi_j(S_1)$ | $\pi_j(R_{-1})$ |
   |---|---|---|
   | $0$ | $1$ | $(y x^{-1} y)^5$ |
   | $1$ | $(x y^{-2})^5$ | $(x y^{-2})^5$ |
   | $2$ | $1$ | $x^{-1} (y^2 x^{-2})^5 x$ |
   | $3$ | $(y^{-1} x^2)^5$ | $1$ |
   | $4$ | $1$ | $1$ |

   In $G_2$, $\pi_3(S_1) = (y^{-1} x^2)^5$ and $\pi_2(R_{-1}) = x^{-1} (y^2 x^{-2})^5 x$ have cyclically reduced $C'(1/10)$ alternating syllables $(y^{-1}, x^2)^5$ and $(y^2, x^{-2})^5$ containing no $\ge 5$-syllable decagon piece (`±1` turns only in $G_2$), so both have infinite order in $G_2$ and $(\pi_2, \pi_3)(\langle S_1, R_{-1} \rangle) \cong \mathbb{Z} \times \mathbb{Z} \le G_2 \times G_2$ (verified in C++ Part 2; note by contrast that in $H_3(\mathbb{F}_5)$ Fox homology all five $v_i$ map to the same central element $(0, 0, 1)$, so $S_1$ and $R_{-1}$ share a single nonzero Fox direction `106 -> 107 / 126`). Nevertheless, at **every** shift $j \in \{0, \dots, 4\}$, either $\pi_j(S_1) = 1$, $\pi_j(R_{-1}) = 1$, or $\pi_j(S_1) = \pi_j(R_{-1}) = (x y^{-2})^5$ ($j = 1$), so `g4_five_retractions_kill_pentagon_commutator` proves in Lean 4 that the length-20 mark commutator
   $$W_{20} \;=\; [S_1, R_{-1}] \;=\; [v_0 v_1 v_2 v_3 v_4,\; v_4 v_3 v_2 v_1 v_0] \qquad (166 \text{ reduced } F_2 \text{ letters})$$
   lies in $\bigcap_{j=0}^4 \ker(\pi_j : Y_4 \to G_2)$ (already in $\bigcap_{j=0}^4 \ker(\pi_j : D_a \to C_5 * C_5)$!). Thus the five retractions $Y_4 \to G_2$ cannot by themselves certify freeness of all $5$ star marks (or even of the 4-mark subsets inside $G_4$ once words reach length $20$ in $\bigcap_{j=0}^4 \ker \pi_j$).
