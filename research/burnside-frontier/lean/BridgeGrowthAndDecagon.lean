-- gemini-6135, #199
import Mathlib.Data.Rat.Defs
import Mathlib.GroupTheory.Nilpotent.LowerCentralSeries
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PositiveGapAndCentralizerFrontier

/-!
Machine-checked Lean 4 formalization for `research/burnside-frontier` (#199):

1. **Lower Central Series Stabilization & Bounded-Root Nilpotent Completeness
   (`lcs_quotient_eq_of_stabilize`, `lcs_le_sup_of_stabilize`, `mem_sup_lcs_all_degrees`,
   `normalClosure_fifth_powers_all_degrees`):**
   - For any group `G` and normal subgroup `N : Subgroup G`, define `lcs G n` to be Mathlib's
     0-indexed lower central series `(⊤ : Subgroup G).lowerCentralSeries n` (so `lcs G 0 = ⊤`,
     `lcs G 1 = ⁅⊤, ⊤⁆`, and `lcs G c = γ_{c+1}(G)` in 1-based notation, e.g. `c = 12` is `γ₁₃(G)`).
   - Proves that if `lcs G c ≤ N ⊔ lcs G (c + 1)`, then the lower central series of `G ⧸ N`
     stabilizes permanently at `c` (`∀ d ≥ c, lcs (G ⧸ N) d = lcs (G ⧸ N) c`), pulling back to
     `∀ d ≥ c, lcs G c ≤ N ⊔ lcs G d`.
   - Deduces that every element `w ∈ N ⊔ lcs G c` (for instance, every `R(2,5)`-trivial word when
     `N` is the normal closure of fifth powers of a finite root dictionary `D` whose class-13
     quotient already matches `R(2,5)`, such as the 33 signed Frattini roots of length `≤ 7` or
     positive roots of length `≤ 9`) lies in `N ⊔ lcs G d` for **every** nilpotent degree `d : ℕ`.
     Hence no cyclically reduced root outside `D` is ever needed modulo `γ_{d+1}(F₂)` at any `d`.

2. **Free-Reduction Length Bounds & Conjugator-Growth Localization (`length_freeRed_le`,
   `conjFifthWord_length`, `evalWord_conjFifthProd_eq_one`,
   `total_conjugated_length_ge_of_magnus_remainder`,
   `bounded_roots_force_conjugator_or_count_growth`,
   `bounded_roots_and_count_force_conjugator_growth`):**
   - Proves `(freeRed w).length ≤ w.length` and models arbitrary products `conjFifthProd factors`
     of conjugated signed fifth powers `gᵢ (rᵢ^±1)⁵ gᵢ⁻¹` of exact length
     `∑ᵢ (5 * |rᵢ| + 2 * |gᵢ|)`.
   - Proves that if the discrepancy `z = w ++ invWord (conjFifthProd factors)` satisfies the
     Magnus lower central series length bound `d + 1 ≤ (freeRed z).length`, then
     `d + 1 ≤ w.length + ∑ᵢ (5 * |rᵢ| + 2 * |gᵢ|)`. When all roots come from a `B`-bounded
     dictionary (`|rᵢ| ≤ B`), `d + 1 ≤ w.length + 5 * B * factors.length + 2 * ∑ᵢ |gᵢ|`; if the
     factor count is also bounded by `M`, `2 * ∑ᵢ |gᵢ| ≥ d + 1 - w.length - 5 * B * M`, localizing
     100% of asymptotic nilpotent growth into the conjugator lengths.

3. **Cross-Edge Length-1 Lemma, Three-Singleton Spoke Obstruction, and `(3/5, 1/5, 0)` Gauss–Bonnet
   Curvature Theorem for `G_{2,diag} = ⟨a, b | a⁵, b⁵, (ab)⁵, (ab⁻¹)⁵, (a²b²)⁵, (a²b⁻²)⁵⟩`
   (`cross_turn_sum_ne_zero`, `trivalent_turn_singleton_and_pairs`,
   `three_singleton_spoke_not_cancel`, `disk_gauss_bonnet_master`,
   `interior_face_curvature_le_zero`, `multi_exterior_face_curvature_le_zero`,
   `single_exterior_ge_six_curvature_le_zero`, `disk_diagram_two_five_edge_boundary_faces`):**
   - Proves in `ZMod 5` that Type-I (`±1`) and Type-II (`±2`) turns never cancel at a valence-2
     vertex (`cross_turn_sum_ne_zero`), that every trivalent interior vertex has one `singleton`
     corner (`CROSS`-`CROSS`) and two equal `pair` corners (`t₂ = t₃ = 2 * t₁`), and that three
     consecutive `singleton` corners force their middle spoke to have length `1` (`S1`, never `S2`).
   - Formalizes the master combinatorial Gauss–Bonnet inequality `4 ≤ ∑_D K(D)` on any 2-connected
     suppressed disk block and proves unconditionally over `ℚ` (with corner weights `3/5` on
     `singleton`, `1/5` on `pair`, `0` on valence `≥ 4`, satisfying `3/5 + 2*(1/5) = 1`) that
     `K(D) ≤ 0` for **every** interior face (`L = 10`), **every** multi-exterior boundary face
     (`e_D ≥ 2`), and **every** single-exterior boundary face with `L_int ≥ 6` (`≤ 4` exterior
     edges), forcing at least two boundary faces with `e_D = 1` and `L_int ≤ 5` (`≥ 5` consecutive
     exterior Bass–Serre edges = `≥ 4` consecutive syllable turns).

4. **Noncommutative Finite-Difference / Hall–Petresco Double-Commutator Equivalence,
   Counter-Rotating Midpoint Five-Squares Equivalence for `J₂`, and 1-Spinal `T₅` Obstruction
   (`j2Word_hall_petresco_in_Z_star_C5`, `j2Word_eq_one_iff_double_commutator`,
   `j2Word_three_element_cocycle_form`, `counter_rotating_midpoint_identities`,
   `j2Word_eq_one_iff_counter_rotating_squares`, `spinal_wreath_ba_pow_five_collapse`):**
   - Proves in `ℤ * C₅` (**using only `y ^ 5 = 1`**) that
     `p⁻¹ * h⁻¹ * evalWord x y j2Word * h * p = q * h ^ 5 * r * q⁻¹ * r⁻¹ * s * p⁻¹ * s⁻¹ * p`
     for the 11-letter word `h = d * t`; hence using **just two fifth powers** `y ^ 5 = 1` and
     `h ^ 5 = 1`, `evalWord x y j2Word = 1 ↔ ⁅q, r⁆ = ⁅p⁻¹, s⁆`, and eliminates `(q, r)` into the
     3-element cocycle commutator identity in `(p, s, h)`.
   - Proves in every group of exponent dividing `5` that `J₂ = 1` is equivalent to the vanishing of
     the five counter-rotating orbit squares `∏_{j ∈ [0,2,4,1,3]} (P_j Q_j)² = 1` around the
     group-theoretic midpoint `P⁻¹` satisfying `Q * P = x * y * x⁻¹` and `P⁻¹ * D⁻¹ * P⁻¹ = E`.
   - Proves that in any 5-fold wreath recursion `(ZMod 5 → G) × ZMod 5`, `(b * a) ^ 5 = 1` together
     with vanishing finitary product `f 0 * f 1 * f 2 * f 3 = 1` forces the spinal coordinate
     `f 4 = 1`, obstructing 1-spinal `Aut(T₅)` realizations already on `(ba)⁵ = 1`.
-/

namespace BurnsideFrontier

open scoped commutatorElement

/-! ## Section 1: Lower Central Series Stabilization & Bounded-Root Nilpotent Completeness -/

/-- `lcs G n` is Mathlib's 0-indexed lower central series `(⊤ : Subgroup G).lowerCentralSeries n`
(`lcs G 0 = ⊤`, `lcs G 1 = ⁅⊤, ⊤⁆`, and `lcs G c` corresponds to `γ_{c+1}(G)`). -/
def lcs (G : Type*) [Group G] (n : ℕ) : Subgroup G :=
  (⊤ : Subgroup G).lowerCentralSeries n

private lemma map_mk_lcs {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (n : ℕ) :
    (lcs G n).map (QuotientGroup.mk' N) = lcs (G ⧸ N) n := by
  unfold lcs
  rw [Subgroup.map_lowerCentralSeries,
    Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)]

private lemma mem_sup_normal_iff_mk {G : Type*} [Group G] (N K : Subgroup G) [N.Normal] (x : G) :
    x ∈ N ⊔ K ↔ QuotientGroup.mk' N x ∈ K.map (QuotientGroup.mk' N) := by
  have hker : K ⊔ N = Subgroup.comap (QuotientGroup.mk' N) (K.map (QuotientGroup.mk' N)) := by
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk']
  rw [sup_comm, hker, Subgroup.mem_comap]

theorem lcs_quotient_eq_of_stabilize {G : Type*} [Group G] (N : Subgroup G) [N.Normal] {c : ℕ}
    (hstab : lcs G c ≤ N ⊔ lcs G (c + 1)) {d : ℕ} (hd : c ≤ d) :
    lcs (G ⧸ N) d = lcs (G ⧸ N) c := by
  have hstep : lcs (G ⧸ N) (c + 1) = lcs (G ⧸ N) c := by
    apply le_antisymm
    · exact Subgroup.lowerCentralSeries_antitone ⊤ (Nat.le_succ c)
    · rw [← map_mk_lcs N c, ← map_mk_lcs N (c + 1), Subgroup.map_le_iff_le_comap]
      intro x hx
      rw [Subgroup.mem_comap, ← mem_sup_normal_iff_mk]
      exact hstab hx
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
  induction m with
  | zero => simp
  | succ m ihm =>
    rw [Nat.add_succ]
    change ⁅lcs (G ⧸ N) (c + m), ⊤⁆ = lcs (G ⧸ N) c
    rw [ihm (Nat.le_add_right c m)]
    exact hstep

theorem lcs_le_sup_of_stabilize {G : Type*} [Group G] (N : Subgroup G) [N.Normal] {c : ℕ}
    (hstab : lcs G c ≤ N ⊔ lcs G (c + 1)) {d : ℕ} (hd : c ≤ d) :
    lcs G c ≤ N ⊔ lcs G d := by
  intro x hx
  rw [mem_sup_normal_iff_mk, map_mk_lcs N d, lcs_quotient_eq_of_stabilize N hstab hd,
    ← map_mk_lcs N c]
  exact Subgroup.mem_map_of_mem _ hx

theorem mem_sup_lcs_all_degrees {G : Type*} [Group G] (N : Subgroup G) [N.Normal] {c : ℕ}
    (hstab : lcs G c ≤ N ⊔ lcs G (c + 1)) {w : G} (hw : w ∈ N ⊔ lcs G c) (d : ℕ) :
    w ∈ N ⊔ lcs G d := by
  by_cases hdc : d ≤ c
  · have hanti : lcs G c ≤ lcs G d := Subgroup.lowerCentralSeries_antitone ⊤ hdc
    exact sup_le_sup_left hanti N hw
  · have hcd : c ≤ d := Nat.le_of_lt (Nat.lt_of_not_ge hdc)
    have hle : N ⊔ lcs G c ≤ N ⊔ lcs G d :=
      sup_le le_sup_left (lcs_le_sup_of_stabilize N hstab hcd)
    exact hle hw

theorem normalClosure_fifth_powers_all_degrees {G : Type*} [Group G] (D : Set G) {c : ℕ}
    (hstab : lcs G c ≤ Subgroup.normalClosure ((fun r ↦ r ^ 5) '' D) ⊔ lcs G (c + 1))
    {w : G} (hw : w ∈ Subgroup.normalClosure ((fun r ↦ r ^ 5) '' D) ⊔ lcs G c) (d : ℕ) :
    w ∈ Subgroup.normalClosure ((fun r ↦ r ^ 5) '' D) ⊔ lcs G d :=
  mem_sup_lcs_all_degrees (Subgroup.normalClosure ((fun r ↦ r ^ 5) '' D)) hstab hw d

/-! ## Section 2: Free-Reduction Length Bounds & Conjugator-Growth Localization -/

private lemma length_freePush_le (c : SignLetter) (w : List SignLetter) :
    (freePush c w).length ≤ w.length + 1 := by
  cases w with
  | nil => simp [freePush]
  | cons d rest =>
    by_cases h : c.isInv d = true
    · simp only [freePush, h, ↓reduceIte, List.length_cons]
      omega
    · have hf : c.isInv d = false := Bool.eq_false_iff.mpr h
      simp [freePush, hf]

theorem length_freeRed_le (w : List SignLetter) : (freeRed w).length ≤ w.length := by
  induction w with
  | nil => simp [freeRed]
  | cons c cs ih =>
    change (freePush c (freeRed cs)).length ≤ (c :: cs).length
    have hp := length_freePush_le c (freeRed cs)
    simp only [List.length_cons]
    omega

private lemma invWord_length (w : List SignLetter) : (invWord w).length = w.length := by
  simp [invWord]

private lemma fifthWord_length (r : List SignLetter) : (fifthWord r).length = 5 * r.length := by
  simp only [fifthWord, List.length_append]
  omega

/-- A single conjugated signed fifth power `g · (r^±1)⁵ · g⁻¹` as a literal word. -/
def conjFifthWord (g r : List SignLetter) (neg : Bool) : List SignLetter :=
  g ++ fifthWord (if neg then invWord r else r) ++ invWord g

theorem conjFifthWord_length (g r : List SignLetter) (neg : Bool) :
    (conjFifthWord g r neg).length = 5 * r.length + 2 * g.length := by
  cases neg <;>
    simp only [conjFifthWord, List.length_append, fifthWord_length, invWord_length, ↓reduceIte,
      Bool.false_eq_true] <;>
    omega

/-- Concatenation of a list of conjugated signed fifth-power triples `(gᵢ, rᵢ, negᵢ)`. -/
def conjFifthProd : List (List SignLetter × List SignLetter × Bool) → List SignLetter
  | [] => []
  | (g, r, neg) :: rest => conjFifthWord g r neg ++ conjFifthProd rest

/-- Exact total letter cost `∑ᵢ (5 * |rᵢ| + 2 * |gᵢ|)` of a conjugated fifth-power product. -/
def conjFifthCost : List (List SignLetter × List SignLetter × Bool) → ℕ
  | [] => 0
  | (g, r, _) :: rest => (5 * r.length + 2 * g.length) + conjFifthCost rest

/-- Sum of conjugator word lengths `∑ᵢ |gᵢ|`. -/
def conjLenSum : List (List SignLetter × List SignLetter × Bool) → ℕ
  | [] => 0
  | (g, _, _) :: rest => g.length + conjLenSum rest

private lemma conjFifthProd_length (factors : List (List SignLetter × List SignLetter × Bool)) :
    (conjFifthProd factors).length = conjFifthCost factors := by
  induction factors with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨g, r, neg⟩
    simp only [conjFifthProd, conjFifthCost, List.length_append, conjFifthWord_length, ih]

theorem evalWord_conjFifthProd_eq_one {G : Type*} [Group G] (h5 : ∀ a : G, a ^ 5 = 1)
    (x y : G) (factors : List (List SignLetter × List SignLetter × Bool)) :
    evalWord x y (conjFifthProd factors) = 1 := by
  have hsingle : ∀ (g r : List SignLetter) (neg : Bool),
      evalWord x y (conjFifthWord g r neg) = 1 := by
    intro g r neg
    have hinv : evalWord x y (invWord g) = (evalWord x y g)⁻¹ := by
      induction g with
      | nil => simp [invWord, evalWord]
      | cons c cs ih =>
        have hlet : evalLetter x y c.inv = (evalLetter x y c)⁻¹ := by
          cases c <;> simp [SignLetter.inv, evalLetter]
        simp only [invWord, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
          evalWord, List.prod_append, List.prod_cons, List.prod_nil, mul_one] at ih ⊢
        rw [ih, hlet]
        group
    have hf : evalWord x y (fifthWord (if neg then invWord r else r)) = 1 := by
      set u := if neg then invWord r else r
      have hp : evalWord x y (fifthWord u) = (evalWord x y u) ^ 5 := by
        simp only [fifthWord, evalWord, List.map_append, List.prod_append, pow_succ, pow_zero,
          one_mul, mul_assoc]
      rw [hp, h5]
    simp only [conjFifthWord, evalWord, List.map_append, List.prod_append] at hf hinv ⊢
    rw [hf, hinv, mul_one, mul_inv_cancel]
  induction factors with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨g, r, neg⟩
    have hhd := hsingle g r neg
    simp only [conjFifthProd, evalWord, List.map_append, List.prod_append] at hhd ih ⊢
    rw [hhd, ih, one_mul]

theorem total_conjugated_length_ge_of_magnus_remainder (w : List SignLetter)
    (factors : List (List SignLetter × List SignLetter × Bool)) {d : ℕ}
    (hmagnus : d + 1 ≤ (freeRed (w ++ invWord (conjFifthProd factors))).length) :
    d + 1 ≤ w.length + conjFifthCost factors := by
  have hred := length_freeRed_le (w ++ invWord (conjFifthProd factors))
  rw [List.length_append, invWord_length, conjFifthProd_length] at hred
  omega

private lemma conjFifthCost_le_of_bounded_roots {B : ℕ}
    (factors : List (List SignLetter × List SignLetter × Bool))
    (hroots : ∀ p ∈ factors, p.2.1.length ≤ B) :
    conjFifthCost factors ≤ 5 * B * factors.length + 2 * conjLenSum factors := by
  induction factors with
  | nil => simp [conjFifthCost, conjLenSum]
  | cons hd tl ih =>
    rcases hd with ⟨g, r, neg⟩
    have hr : r.length ≤ B := hroots (g, r, neg) List.mem_cons_self
    have htl : conjFifthCost tl ≤ 5 * B * tl.length + 2 * conjLenSum tl :=
      ih (fun p hp ↦ hroots p (List.mem_cons_of_mem _ hp))
    simp only [conjFifthCost, conjLenSum, List.length_cons]
    nlinarith

theorem bounded_roots_force_conjugator_or_count_growth (w : List SignLetter)
    (factors : List (List SignLetter × List SignLetter × Bool)) {B d : ℕ}
    (hroots : ∀ p ∈ factors, p.2.1.length ≤ B)
    (hmagnus : d + 1 ≤ (freeRed (w ++ invWord (conjFifthProd factors))).length) :
    d + 1 ≤ w.length + 5 * B * factors.length + 2 * conjLenSum factors := by
  have h1 := total_conjugated_length_ge_of_magnus_remainder w factors hmagnus
  have h2 := conjFifthCost_le_of_bounded_roots factors hroots
  omega

theorem bounded_roots_and_count_force_conjugator_growth (w : List SignLetter)
    (factors : List (List SignLetter × List SignLetter × Bool)) {B M d : ℕ}
    (hroots : ∀ p ∈ factors, p.2.1.length ≤ B)
    (hcount : factors.length ≤ M)
    (hmagnus : d + 1 ≤ (freeRed (w ++ invWord (conjFifthProd factors))).length) :
    d + 1 ≤ w.length + 5 * B * M + 2 * conjLenSum factors := by
  have h1 := bounded_roots_force_conjugator_or_count_growth w factors hroots hmagnus
  have hmul : 5 * B * factors.length ≤ 5 * B * M := Nat.mul_le_mul_left (5 * B) hcount
  omega

/-! ## Section 3: Cross-Edge Turn Algebra & `(3/5, 1/5, 0)` Gauss–Bonnet Curvature -/

/-- Type-I decagon turns `(ab)^±5, (ab⁻¹)^±5` have exponent `±1 (mod 5)`. -/
def isTypeITurn (t : ZMod 5) : Prop :=
  t = 1 ∨ t = -1

/-- Type-II diagonal decagon turns `(a²b²)^±5, (a²b⁻²)^±5` have exponent `±2 (mod 5)`. -/
def isTypeIITurn (t : ZMod 5) : Prop :=
  t = 2 ∨ t = -2

theorem cross_turn_sum_ne_zero {t₁ t₂ : ZMod 5} (h₁ : isTypeITurn t₁) (h₂ : isTypeIITurn t₂) :
    t₁ + t₂ ≠ 0 := by
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> decide

theorem trivalent_turn_singleton_and_pairs {t₁ t₂ t₃ : ZMod 5} (hsum : t₁ + t₂ + t₃ = 0) :
    (¬ (isTypeITurn t₁ ∧ isTypeITurn t₂ ∧ isTypeITurn t₃)) ∧
    (¬ (isTypeIITurn t₁ ∧ isTypeIITurn t₂ ∧ isTypeIITurn t₃)) ∧
    (isTypeIITurn t₁ → isTypeITurn t₂ → isTypeITurn t₃ → t₂ = t₃ ∧ t₂ = 2 * t₁) ∧
    (isTypeITurn t₁ → isTypeIITurn t₂ → isTypeIITurn t₃ → t₂ = t₃ ∧ t₂ = 2 * t₁) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨h₁, h₂, h₃⟩
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> rcases h₃ with rfl | rfl <;>
       revert hsum <;> decide
  · rintro ⟨h₁, h₂, h₃⟩
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> rcases h₃ with rfl | rfl <;>
      revert hsum <;> decide
  · intro h₁ h₂ h₃
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> rcases h₃ with rfl | rfl <;>
      revert hsum <;> decide
  · intro h₁ h₂ h₃
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> rcases h₃ with rfl | rfl <;>
      revert hsum <;> decide

theorem three_singleton_spoke_not_cancel {α : ZMod 5} (hα : isTypeITurn α ∨ isTypeIITurn α) :
    (2 * α) + (2 * α) ≠ 0 := by
  rcases hα with (rfl | rfl) | (rfl | rfl) <;> decide

/-- Suppressed internal side classes in a reduced `G_{2,diag}` Bass–Serre disk diagram:
`c1` = Type-I/Type-II cross edge (strictly length 1 by `cross_turn_sum_ne_zero`);
`s1` = same-type edge of length 1; `s2` = same-type arc of length 2. -/
inductive SideKind where
  | c1 : SideKind
  | s1 : SideKind
  | s2 : SideKind
  deriving DecidableEq, Repr

/-- Number of original Bass–Serre decagon edges consumed by a suppressed internal side. -/
def SideKind.edgeLen : SideKind → ℕ
  | .c1 => 1
  | .s1 => 1
  | .s2 => 2

/-- Maximum corner weight `β(c)` in `K(D) = 4 - i_D - e_D + ∑ β(c)` at `(β_sing, β_pair, β_≥4) =
(3/5, 1/5, 0)`: `3/5` between two `c1` sides, `1/5` between `c1` and `s1`/`s2`, and `0` otherwise
(note `3/5 + 2 * (1/5) = 1` at every trivalent interior vertex). -/
def maxCornerWeight : SideKind → SideKind → ℚ
  | .c1, .c1 => 3 / 5
  | .c1, .s1 => 1 / 5
  | .c1, .s2 => 1 / 5
  | .s1, .c1 => 1 / 5
  | .s2, .c1 => 1 / 5
  | _,   _   => 0

/-- Total original Bass–Serre edges consumed by a list of suppressed internal sides. -/
def chainEdgeLen : List SideKind → ℕ
  | [] => 0
  | s :: rest => s.edgeLen + chainEdgeLen rest

/-- Open-chain corner weight sum across consecutive pairs of internal sides. -/
def openChainWeight : List SideKind → ℚ
  | [] => 0
  | [_] => 0
  | s₁ :: s₂ :: rest => maxCornerWeight s₁ s₂ + openChainWeight (s₂ :: rest)

private def cyclicAux (first prev : SideKind) : List SideKind → ℚ
  | [] => maxCornerWeight prev first
  | cur :: rest => maxCornerWeight prev cur + cyclicAux first cur rest

/-- Cyclic corner weight sum around an interior face (`e_D = 0`). -/
def cyclicFaceWeight : List SideKind → ℚ
  | [] => 0
  | s₀ :: rest => cyclicAux s₀ s₀ rest

/-- Master combinatorial Gauss–Bonnet inequality for a 2-connected suppressed plane disk block:
if `f - E_i + V_i = 1`, `∑_D i_D = 2 E_i`, `∑_D e_D = V_b`, every boundary vertex has at least
one incident interior edge (`2 E_i ≥ degSum_i + V_b`), and interior corner weights at `V_i`
satisfy `cornerSum ≥ 4 V_i - degSum_i` (since `4 - 3 = 1 = 3/5 + 1/5 + 1/5` at `deg = 3` and
`4 - deg ≤ 0` for `deg ≥ 4`), then `4 ≤ 4 f - 2 E_i - V_b + cornerSum = ∑_D K(D)`. -/
theorem disk_gauss_bonnet_master {f Ei Vi Vb degSumI : ℕ} {cornerSum : ℚ}
    (heuler : (f : ℚ) - (Ei : ℚ) + (Vi : ℚ) = 1)
    (hhand : (degSumI : ℚ) + (Vb : ℚ) ≤ 2 * (Ei : ℚ))
    (hcorners : 4 * (Vi : ℚ) - (degSumI : ℚ) ≤ cornerSum) :
    (4 : ℚ) ≤ 4 * (f : ℚ) - 2 * (Ei : ℚ) - (Vb : ℚ) + cornerSum := by
  linarith

private lemma maxCornerWeight_le_edgeLen (s₁ s₂ : SideKind) :
    maxCornerWeight s₁ s₂ ≤ 1 - ((s₁.edgeLen : ℚ) + (s₂.edgeLen : ℚ)) / 5 := by
  cases s₁ <;> cases s₂ <;> norm_num [maxCornerWeight, SideKind.edgeLen]

private lemma cyclicAux_le (first prev : SideKind) (rest : List SideKind) :
    cyclicAux first prev rest ≤
      (rest.length : ℚ) + 1 -
        (2 * (chainEdgeLen rest : ℚ) + (prev.edgeLen : ℚ) + (first.edgeLen : ℚ)) / 5 := by
  induction rest generalizing prev with
  | nil =>
    simp only [cyclicAux, List.length_nil, Nat.cast_zero, zero_add, chainEdgeLen, mul_zero]
    exact maxCornerWeight_le_edgeLen prev first
  | cons cur tl ih =>
    simp only [cyclicAux, List.length_cons, Nat.cast_add, Nat.cast_one, chainEdgeLen]
    have hstep := maxCornerWeight_le_edgeLen prev cur
    have htl := ih cur
    linarith

theorem interior_face_curvature_le_zero (sides : List SideKind) (hne : sides ≠ [])
    (hlen : 10 ≤ chainEdgeLen sides) :
    (4 : ℚ) - (sides.length : ℚ) + cyclicFaceWeight sides ≤ 0 := by
  cases sides with
  | nil => contradiction
  | cons s₀ rest =>
    simp only [cyclicFaceWeight, List.length_cons, Nat.cast_add, Nat.cast_one, chainEdgeLen,
      Nat.cast_add] at hlen ⊢
    have haux := cyclicAux_le s₀ s₀ rest
    have h10 : (10 : ℚ) ≤ (s₀.edgeLen : ℚ) + (chainEdgeLen rest : ℚ) := by exact_mod_cast hlen
    linarith

private lemma maxCornerWeight_le_three_fifths (s₁ s₂ : SideKind) :
    maxCornerWeight s₁ s₂ ≤ 3 / 5 := by
  cases s₁ <;> cases s₂ <;> norm_num [maxCornerWeight]

private lemma openChainWeight_le_three_fifths (c : List SideKind) (hne : c ≠ []) :
    openChainWeight c ≤ (3 / 5 : ℚ) * ((c.length : ℚ) - 1) := by
  induction c with
  | nil => contradiction
  | cons s₁ rest ih =>
    cases rest with
    | nil => simp [openChainWeight]
    | cons s₂ tl =>
      have hw := maxCornerWeight_le_three_fifths s₁ s₂
      have htl := ih (List.cons_ne_nil s₂ tl)
      simp only [openChainWeight, List.length_cons, Nat.cast_add, Nat.cast_one] at htl ⊢
      linarith

private lemma nonempty_chain_delta_le_neg_two (c : List SideKind) (hne : c ≠ []) :
    -(1 : ℚ) - (c.length : ℚ) + openChainWeight c ≤ -2 := by
  have hw := openChainWeight_le_three_fifths c hne
  have hpos : (1 : ℚ) ≤ (c.length : ℚ) := by
    have : 1 ≤ c.length := List.length_pos_iff.mpr hne
    exact_mod_cast this
  linarith

private lemma sum_chains_le_neg_two_mul (chains : List (List SideKind))
    (hne : ∀ c ∈ chains, c ≠ []) :
    (chains.map fun c ↦ -(1 : ℚ) - (c.length : ℚ) + openChainWeight c).sum ≤
      -2 * (chains.length : ℚ) := by
  induction chains with
  | nil => simp
  | cons hd tl ih =>
    have hhd := nonempty_chain_delta_le_neg_two hd (hne hd List.mem_cons_self)
    have htl := ih (fun c hc ↦ hne c (List.mem_cons_of_mem _ hc))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

theorem multi_exterior_face_curvature_le_zero (chains : List (List SideKind))
    (hge2 : 2 ≤ chains.length) (hne : ∀ c ∈ chains, c ≠ []) :
    (4 : ℚ) + (chains.map fun c ↦ -(1 : ℚ) - (c.length : ℚ) + openChainWeight c).sum ≤ 0 := by
  have hsum := sum_chains_le_neg_two_mul chains hne
  have hlen : (2 : ℚ) ≤ (chains.length : ℚ) := by exact_mod_cast hge2
  linarith

private lemma chainEdgeLen_le_two_mul (c : List SideKind) :
    chainEdgeLen c ≤ 2 * c.length := by
  induction c with
  | nil => simp [chainEdgeLen]
  | cons s rest ih =>
    cases s <;> simp only [chainEdgeLen, SideKind.edgeLen, List.length_cons] <;> omega

private lemma maxCornerWeight_s2_left (s : SideKind) : maxCornerWeight .s2 s ≤ 1 / 5 := by
  cases s <;> norm_num [maxCornerWeight]

private lemma maxCornerWeight_s2_right (s : SideKind) : maxCornerWeight s .s2 ≤ 1 / 5 := by
  cases s <;> norm_num [maxCornerWeight]

theorem single_exterior_ge_six_curvature_le_zero (c : List SideKind)
    (hlen : 6 ≤ chainEdgeLen c) :
    (4 : ℚ) - 1 - (c.length : ℚ) + openChainWeight c ≤ 0 := by
  have h2m := chainEdgeLen_le_two_mul c
  have hm3 : 3 ≤ c.length := by omega
  by_cases hm6 : 6 ≤ c.length
  · have hne : c ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hw := openChainWeight_le_three_fifths c hne
    have hmc : (6 : ℚ) ≤ (c.length : ℚ) := by exact_mod_cast hm6
    linarith
  · have h345 : c.length = 3 ∨ c.length = 4 ∨ c.length = 5 := by omega
    rcases h345 with hmlen | hmlen | hmlen
    · -- m = 3 with L >= 6 forces [.s2, .s2, .s2]
      rcases c with _ | ⟨s₁, _ | ⟨s₂, _ | ⟨s₃, _ | _⟩⟩⟩ <;> simp at hmlen
      cases s₁ <;> cases s₂ <;> cases s₃ <;>
        simp only [chainEdgeLen, SideKind.edgeLen] at hlen <;>
        try omega
      norm_num [openChainWeight, maxCornerWeight]
    · -- m = 4 with L >= 6: at least two sides are .s2
      rcases c with _ | ⟨s₁, _ | ⟨s₂, _ | ⟨s₃, _ | ⟨s₄, _ | _⟩⟩⟩⟩ <;> simp at hmlen
      cases s₁ <;> cases s₂ <;> cases s₃ <;> cases s₄ <;>
        simp only [chainEdgeLen, SideKind.edgeLen] at hlen <;>
        try omega
      all_goals norm_num [openChainWeight, maxCornerWeight]
    · -- m = 5 with L >= 6: at least one side is .s2, so at least one of the 4 corners <= 1/5
      rcases c with _ | ⟨s₁, _ | ⟨s₂, _ | ⟨s₃, _ | ⟨s₄, _ | ⟨s₅, _ | _⟩⟩⟩⟩⟩ <;>
        simp at hmlen
      have hw12 := maxCornerWeight_le_three_fifths s₁ s₂
      have hw23 := maxCornerWeight_le_three_fifths s₂ s₃
      have hw34 := maxCornerWeight_le_three_fifths s₃ s₄
      have hw45 := maxCornerWeight_le_three_fifths s₄ s₅
      have hhas_s2 : s₁ = .s2 ∨ s₂ = .s2 ∨ s₃ = .s2 ∨ s₄ = .s2 ∨ s₅ = .s2 := by
        by_contra hno
        simp only [not_or] at hno
        rcases hno with ⟨h1, h2, h3, h4, h5⟩
        have l1 : s₁.edgeLen = 1 := by cases s₁ <;> simp_all [SideKind.edgeLen]
        have l2 : s₂.edgeLen = 1 := by cases s₂ <;> simp_all [SideKind.edgeLen]
        have l3 : s₃.edgeLen = 1 := by cases s₃ <;> simp_all [SideKind.edgeLen]
        have l4 : s₄.edgeLen = 1 := by cases s₄ <;> simp_all [SideKind.edgeLen]
        have l5 : s₅.edgeLen = 1 := by cases s₅ <;> simp_all [SideKind.edgeLen]
        simp only [chainEdgeLen, l1, l2, l3, l4, l5] at hlen
        omega
      simp only [openChainWeight, List.length_cons, List.length_nil]
      push_cast
      rcases hhas_s2 with rfl | rfl | rfl | rfl | rfl
      · have hs := maxCornerWeight_s2_left s₂; linarith
      · have hs := maxCornerWeight_s2_right s₁; linarith
      · have hs := maxCornerWeight_s2_right s₂; linarith
      · have hs := maxCornerWeight_s2_right s₃; linarith
      · have hs := maxCornerWeight_s2_right s₄; linarith

/-- Arithmetic pigeonhole step for multi-face disk blocks: for any list of face curvatures
`curvs : List ℚ` with total curvature `4 ≤ curvs.sum` and per-face upper bound `∀ k ∈ curvs, k ≤ 2`
(which holds on multi-face `f ≥ 2` blocks where every face with `K(D) > 0` has `e_D = 1` and
`i_D ≥ 1`, whereas a single decagon face `f = 1` has `i_D = 0` and `K(D) = 3`), at least two
entries satisfy `0 < k`. -/
theorem disk_diagram_two_five_edge_boundary_faces (curvs : List ℚ)
    (hsum : (4 : ℚ) ≤ curvs.sum) (hcap : ∀ k ∈ curvs, k ≤ 2) :
    2 ≤ (curvs.filter fun k ↦ decide (0 < k)).length := by
  have hfilter_le : ∀ l : List ℚ, (∀ k ∈ l, k ≤ 2) →
      l.sum ≤ 2 * ((l.filter fun k ↦ decide (0 < k)).length : ℚ) := by
    intro l hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      have hx : x ≤ 2 := hl x List.mem_cons_self
      have hxs := ih (fun k hk ↦ hl k (List.mem_cons_of_mem _ hk))
      by_cases hpos : 0 < x
      · have hd : decide (0 < x) = true := decide_eq_true hpos
        simp only [List.filter_cons, hd, ↓reduceIte, List.sum_cons, List.length_cons,
          Nat.cast_add, Nat.cast_one]
        linarith
      · have hd : decide (0 < x) = false := decide_eq_false hpos
        have hx0 : x ≤ 0 := le_of_not_gt hpos
        simp only [List.filter_cons, hd, Bool.false_eq_true, ↓reduceIte, List.sum_cons]
        linarith
  have hbound := hfilter_le curvs hcap
  have hge2 : (2 : ℚ) ≤ ((curvs.filter fun k ↦ decide (0 < k)).length : ℚ) := by linarith
  exact_mod_cast hge2

/-! ## Section 4: Hall–Petresco Double-Commutator, Counter-Rotating Squares & Spinal Obstruction -/

private lemma mul_self_eq_sq {G : Type*} [Monoid G] (a : G) : a * a = a ^ 2 := (sq a).symm

private lemma mul_mul_self_eq_sq {G : Type*} [Monoid G] (a b : G) : a * b * b = a * b ^ 2 := by
  rw [mul_assoc, ← sq]

private lemma pow2_expand {G : Type*} [Monoid G] (w : G) : w ^ 2 = w * w := sq w

private lemma pow3_expand {G : Type*} [Monoid G] (w : G) : w ^ 3 = w * w * w := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]

private lemma pow5_expand {G : Type*} [Monoid G] (w : G) : w ^ 5 = w * w * w * w * w := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]

private lemma conj_zpow {G : Type*} [Group G] (g h : G) (i : ℤ) :
    g * h ^ i * g⁻¹ = (g * h * g⁻¹) ^ i := by
  induction i using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, zpow_add_one, ← ih]
    group
  | pred k ih =>
    rw [zpow_sub_one, zpow_sub_one, ← ih]
    group

/-- Exact Hall–Petresco / noncommutative finite-difference identity for `J₂` in `ℤ * C₅`
(**using only `y ^ 5 = 1`**, without `x ^ 5 = 1` or any other fifth power): conjugating `J₂` by
`h * p` yields `q * h ^ 5 * r * q⁻¹ * r⁻¹ * s * p⁻¹ * s⁻¹ * p`, isolating the single 11-letter
fifth power `h ^ 5` separating `J₂` from `⁅q, r⁆ * ⁅s, p⁻¹⁆`. -/
theorem j2Word_hall_petresco_in_Z_star_C5 {G : Type*} [Group G] (x y : G) (hb5 : y ^ 5 = 1) :
    let c := x * y * x⁻¹ * y⁻¹
    let d := x * c * x⁻¹
    let y₁ := x * y ^ 3 * x⁻¹
    let t := y⁻¹ * y₁
    let h := d * t
    let k₁ := t⁻¹ * y₁⁻¹ * t * y₁
    let k₂ := t⁻¹ * (y₁⁻¹ ^ 2) * t * (y₁ ^ 2)
    let p := h * k₁ * h⁻¹
    let q := h ^ 2 * k₂ * (h ^ 2)⁻¹
    let r := (h ^ 2)⁻¹ * (y₁ ^ 2) * (h ^ 2)⁻¹
    let s := h⁻¹ * y₁ * h⁻¹
    p⁻¹ * h⁻¹ * evalWord x y j2Word * h * p =
      q * h ^ 5 * r * q⁻¹ * r⁻¹ * s * p⁻¹ * s⁻¹ * p := by
  intro c d y₁ t h k₁ k₂ p q r s
  have hyinv3_inv : (y⁻¹ ^ 3)⁻¹ = (y ^ 2)⁻¹ := by
    have hyinv3 : y⁻¹ ^ 3 = y ^ 2 := by
      calc
        y⁻¹ ^ 3 = (y ^ 5)⁻¹ * y ^ 2 := by group
        _ = 1⁻¹ * y ^ 2 := by rw [hb5]
        _ = y ^ 2 := by group
    rw [hyinv3]
  have hyinv4 : y⁻¹ ^ 4 = y := by
    calc
      y⁻¹ ^ 4 = (y ^ 5)⁻¹ * y := by group
      _ = 1⁻¹ * y := by rw [hb5]
      _ = y := by group
  have hy₁5 : y₁ ^ 5 = 1 := by
    have h15 : (y ^ 3) ^ 5 = 1 := by
      calc
        (y ^ 3) ^ 5 = (y ^ 5) ^ 3 := by group
        _ = 1 ^ 3 := by rw [hb5]
        _ = 1 := by group
    calc
      y₁ ^ 5 = x * (y ^ 3) ^ 5 * x⁻¹ := by
        rw [pow5_expand y₁]
        dsimp only [y₁]
        group
      _ = x * 1 * x⁻¹ := by rw [h15]
      _ = 1 := by group
  have hy₁3_inv : (y₁ ^ 3)⁻¹ = y₁ ^ 2 := by
    have hy₁3 : y₁ ^ 3 = (y₁ ^ 2)⁻¹ := by
      calc
        y₁ ^ 3 = y₁ ^ 5 * (y₁ ^ 2)⁻¹ := by group
        _ = 1 * (y₁ ^ 2)⁻¹ := by rw [hy₁5]
        _ = (y₁ ^ 2)⁻¹ := one_mul _
    rw [hy₁3, inv_inv]
  have hy₁4 : y₁ ^ 4 = y₁⁻¹ := by
    calc
      y₁ ^ 4 = y₁ ^ 5 * y₁⁻¹ := by group
      _ = 1 * y₁⁻¹ := by rw [hy₁5]
      _ = y₁⁻¹ := one_mul _
  have hy₁_pow : ∀ j : ℕ, x * y ^ (3 * j) * x⁻¹ = y₁ ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hmul : 3 * (j + 1) = 3 * j + 3 := by omega
      calc
        x * y ^ (3 * (j + 1)) * x⁻¹ = (x * y ^ (3 * j) * x⁻¹) * y₁ := by
          rw [hmul, pow_add]
          dsimp only [y₁]
          group
        _ = y₁ ^ j * y₁ := by rw [ih]
        _ = y₁ ^ (j + 1) := by group
  have hterm : ∀ j : ℕ,
      (y⁻¹ ^ j * x * y ^ (3 * j)) * c * (y⁻¹ ^ j * x * y ^ (3 * j))⁻¹ =
        y⁻¹ ^ j * y₁ ^ j * d * (y₁ ^ j)⁻¹ * (y⁻¹ ^ j)⁻¹ := by
    intro j
    have hpj := hy₁_pow j
    calc
      (y⁻¹ ^ j * x * y ^ (3 * j)) * c * (y⁻¹ ^ j * x * y ^ (3 * j))⁻¹
          = y⁻¹ ^ j * (x * y ^ (3 * j) * x⁻¹) * d *
              (x * y ^ (3 * j) * x⁻¹)⁻¹ * (y⁻¹ ^ j)⁻¹ := by
        dsimp only [d]
        group
      _ = y⁻¹ ^ j * y₁ ^ j * d * (y₁ ^ j)⁻¹ * (y⁻¹ ^ j)⁻¹ := by rw [hpj]
  have hj2 := j2Word_eq_five_conjugates_of_pow_five x y hb5
  dsimp only at hj2
  change p⁻¹ * h⁻¹ * evalWord x y j2Word * h * p = _
  rw [hj2, hterm 0, hterm 1, hterm 2, hterm 3, hterm 4]
  simp only [pow_zero, pow_one]
  rw [hy₁3_inv, hy₁4, hyinv3_inv, hyinv4]
  have htel :
      (1 * 1 * d * 1⁻¹ * 1⁻¹) *
        (y⁻¹ * y₁ * d * y₁⁻¹ * y⁻¹⁻¹) *
        (y⁻¹ ^ 2 * y₁ ^ 2 * d * (y₁ ^ 2)⁻¹ * (y⁻¹ ^ 2)⁻¹) *
        (y⁻¹ ^ 3 * y₁ ^ 3 * d * y₁ ^ 2 * (y ^ 2)⁻¹) *
        (y * y₁⁻¹ * d * y₁⁻¹⁻¹ * y⁻¹) =
      h * (h * k₁) * (h * k₂) * (h * y₁ ^ 2 * k₂⁻¹ * (y₁ ^ 2)⁻¹) * (h * y₁ * k₁⁻¹ * y₁⁻¹) := by
    dsimp only [h, k₁, k₂, t]
    group
    simp only [mul_mul_self_eq_sq]
    group
  rw [htel]
  dsimp only [p, q, r, s]
  group
  simp only [mul_self_eq_sq, mul_mul_self_eq_sq]
  group

/-- Using **only two fifth powers** `y ^ 5 = 1` and `h ^ 5 = 1` (hence in every group of exponent
dividing `5`), `J₂ = 1` is equivalent to the double-commutator equation `⁅q, r⁆ = ⁅p⁻¹, s⁆`. -/
theorem j2Word_eq_one_iff_double_commutator {G : Type*} [Group G] (x y : G)
    (hb5 : y ^ 5 = 1)
    (hh5 : (x * (x * y * x⁻¹ * y⁻¹) * x⁻¹ * (y⁻¹ * (x * y ^ 3 * x⁻¹))) ^ 5 = 1) :
    let c := x * y * x⁻¹ * y⁻¹
    let d := x * c * x⁻¹
    let y₁ := x * y ^ 3 * x⁻¹
    let t := y⁻¹ * y₁
    let h := d * t
    let k₁ := t⁻¹ * y₁⁻¹ * t * y₁
    let k₂ := t⁻¹ * (y₁⁻¹ ^ 2) * t * (y₁ ^ 2)
    let p := h * k₁ * h⁻¹
    let q := h ^ 2 * k₂ * (h ^ 2)⁻¹
    let r := (h ^ 2)⁻¹ * (y₁ ^ 2) * (h ^ 2)⁻¹
    let s := h⁻¹ * y₁ * h⁻¹
    evalWord x y j2Word = 1 ↔ ⁅q, r⁆ = ⁅p⁻¹, s⁆ := by
  intro c d y₁ t h k₁ k₂ p q r s
  have hhp := j2Word_hall_petresco_in_Z_star_C5 x y hb5
  dsimp only at hhp
  change p⁻¹ * h⁻¹ * evalWord x y j2Word * h * p =
    q * h ^ 5 * r * q⁻¹ * r⁻¹ * s * p⁻¹ * s⁻¹ * p at hhp
  have h5_loc : h ^ 5 = 1 := hh5
  rw [h5_loc] at hhp
  have hcomm_prod : p⁻¹ * h⁻¹ * evalWord x y j2Word * h * p = ⁅q, r⁆ * ⁅s, p⁻¹⁆ := by
    rw [hhp]
    simp only [commutatorElement_def]
    group
  constructor
  · intro hw
    rw [hw] at hcomm_prod
    have h1 : ⁅q, r⁆ * ⁅s, p⁻¹⁆ = 1 := by
      calc
        ⁅q, r⁆ * ⁅s, p⁻¹⁆ = p⁻¹ * h⁻¹ * 1 * h * p := hcomm_prod.symm
        _ = 1 := by group
    calc
      ⁅q, r⁆ = (⁅q, r⁆ * ⁅s, p⁻¹⁆) * (⁅s, p⁻¹⁆)⁻¹ := by group
      _ = 1 * (⁅s, p⁻¹⁆)⁻¹ := by rw [h1]
      _ = ⁅p⁻¹, s⁆ := by
        simp only [commutatorElement_def]
        group
  · intro hqr
    have hprod1 : ⁅q, r⁆ * ⁅s, p⁻¹⁆ = 1 := by
      rw [hqr]
      simp only [commutatorElement_def]
      group
    rw [hprod1] at hcomm_prod
    calc
      evalWord x y j2Word = h * p * (p⁻¹ * h⁻¹ * evalWord x y j2Word * h * p) * p⁻¹ * h⁻¹ := by
        group
      _ = h * p * 1 * p⁻¹ * h⁻¹ := by rw [hcomm_prod]
      _ = 1 := by group

/-- Cocycle elimination in an arbitrary group: `(q, r)` are expressed directly in terms of the
three elements `(p, s, h)`. -/
theorem j2Word_three_element_cocycle_form {G : Type*} [Group G] (t y₁ h : G) :
    let k₁ := t⁻¹ * y₁⁻¹ * t * y₁
    let k₂ := t⁻¹ * (y₁⁻¹ ^ 2) * t * (y₁ ^ 2)
    let p := h * k₁ * h⁻¹
    let q := h ^ 2 * k₂ * (h ^ 2)⁻¹
    let r := (h ^ 2)⁻¹ * (y₁ ^ 2) * (h ^ 2)⁻¹
    let s := h⁻¹ * y₁ * h⁻¹
    q = (h * p * h⁻¹) * ((h * s⁻¹ * (h ^ 2)⁻¹) * p * (h * s⁻¹ * (h ^ 2)⁻¹)⁻¹) ∧
      r = (h⁻¹ * s * h) * (h * s * h⁻¹) := by
  intro k₁ k₂ p q r s
  constructor <;> dsimp only [p, q, r, s, k₁, k₂] <;> simp only [pow_succ, pow_zero] <;> group

private lemma norm_base_identities {G : Type*} [Group G] (h5 : ∀ g : G, g ^ 5 = 1) (u v : G) :
    let X := v
    let Y := u * v * u⁻¹
    let Z := u ^ 2 * v * (u ^ 2)⁻¹
    let D := u ^ 3 * v * (u ^ 3)⁻¹
    D⁻¹ * (X * Y * Z) * D = Z * Y * X ∧
      D⁻¹ * Y * D = (Z * Y * X) * (Z⁻¹ * Y * Z) * (X * Y * Z)⁻¹ := by
  intro X Y Z D
  let E := u ^ 4 * v * (u ^ 4)⁻¹
  have hu5 : u ^ 5 = 1 := h5 u
  have hu6 : u ^ 6 = u := by
    calc
      u ^ 6 = u ^ 5 * u := by group
      _ = 1 * u := by rw [hu5]
      _ = u := one_mul _
  have hu8 : u ^ 8 = u ^ 3 := by
    calc
      u ^ 8 = u ^ 5 * u ^ 3 := by group
      _ = 1 * u ^ 3 := by rw [hu5]
      _ = u ^ 3 := one_mul _
  have hu10 : u ^ 10 = 1 := by
    calc
      u ^ 10 = u ^ 5 * u ^ 5 := by group
      _ = 1 * 1 := by rw [hu5]
      _ = 1 := mul_one _
  have hN1 : X * Y * Z * D * E = 1 := by
    calc
      X * Y * Z * D * E = (v * u) ^ 5 * (u ^ 5)⁻¹ := by
        rw [pow5_expand (v * u)]
        dsimp only [X, Y, Z, D, E]
        group
      _ = 1 * 1⁻¹ := by rw [h5 (v * u), hu5]
      _ = 1 := by group
  have hN2 : E * D * Z * Y * X = 1 := by
    have hinv : X⁻¹ * Y⁻¹ * Z⁻¹ * D⁻¹ * E⁻¹ = 1 := by
      calc
        X⁻¹ * Y⁻¹ * Z⁻¹ * D⁻¹ * E⁻¹ = (v⁻¹ * u) ^ 5 * (u ^ 5)⁻¹ := by
          rw [pow5_expand (v⁻¹ * u)]
          dsimp only [X, Y, Z, D, E]
          group
        _ = 1 * 1⁻¹ := by rw [h5 (v⁻¹ * u), hu5]
        _ = 1 := by group
    calc
      E * D * Z * Y * X = (X⁻¹ * Y⁻¹ * Z⁻¹ * D⁻¹ * E⁻¹)⁻¹ := by group
      _ = 1⁻¹ := by rw [hinv]
      _ = 1 := inv_one
  have hN3 : X * Z * E * Y * D = 1 := by
    have hexp : (v * u ^ 2) ^ 5 =
        v * (u ^ 2 * v * (u ^ 2)⁻¹) * (u ^ 4 * v * (u ^ 4)⁻¹) *
          (u ^ 6 * v * (u ^ 6)⁻¹) * (u ^ 8 * v * (u ^ 8)⁻¹) * u ^ 10 := by
      rw [pow5_expand (v * u ^ 2)]
      group
    rw [hu6, hu8, hu10, mul_one] at hexp
    dsimp only [X, Y, Z, D, E]
    rw [← hexp]
    exact h5 (v * u ^ 2)
  have hE : E = D⁻¹ * Z⁻¹ * Y⁻¹ * X⁻¹ := by
    calc
      E = (X * Y * Z * D)⁻¹ * (X * Y * Z * D * E) := by group
      _ = (X * Y * Z * D)⁻¹ * 1 := by rw [hN1]
      _ = D⁻¹ * Z⁻¹ * Y⁻¹ * X⁻¹ := by group
  have h1 : D⁻¹ * (X * Y * Z) * D = Z * Y * X := by
    rw [hE] at hN2
    have hinv1 : D⁻¹ * (X * Y * Z)⁻¹ * D = (Z * Y * X)⁻¹ := by
      calc
        D⁻¹ * (X * Y * Z)⁻¹ * D = (D⁻¹ * Z⁻¹ * Y⁻¹ * X⁻¹ * D * Z * Y * X) * (Z * Y * X)⁻¹ := by
          group
        _ = 1 * (Z * Y * X)⁻¹ := by rw [hN2]
        _ = (Z * Y * X)⁻¹ := one_mul _
    calc
      D⁻¹ * (X * Y * Z) * D = (D⁻¹ * (X * Y * Z)⁻¹ * D)⁻¹ := by group
      _ = ((Z * Y * X)⁻¹)⁻¹ := by rw [hinv1]
      _ = Z * Y * X := inv_inv _
  have h2 : D⁻¹ * Y * D = (Z * Y * X) * (Z⁻¹ * Y * Z) * (X * Y * Z)⁻¹ := by
    rw [hE] at hN3
    have hsub : D⁻¹ * (X * Y * Z)⁻¹ * Y * D = Z⁻¹ * X⁻¹ := by
      calc
        D⁻¹ * (X * Y * Z)⁻¹ * Y * D = (X * Z)⁻¹ * (X * Z * (D⁻¹ * Z⁻¹ * Y⁻¹ * X⁻¹) * Y * D) := by
          group
        _ = (X * Z)⁻¹ * 1 := by rw [hN3]
        _ = Z⁻¹ * X⁻¹ := by group
    calc
      D⁻¹ * Y * D = (D⁻¹ * (X * Y * Z) * D) * (D⁻¹ * (X * Y * Z)⁻¹ * Y * D) := by group
      _ = (Z * Y * X) * (Z⁻¹ * X⁻¹) := by rw [h1, hsub]
      _ = (Z * Y * X) * (Z⁻¹ * Y * Z) * (X * Y * Z)⁻¹ := by group
  exact ⟨h1, h2⟩

private lemma shear_recurrences {G : Type*} [Group G] (h5 : ∀ g : G, g ^ 5 = 1)
    (x y : G) (i : ℤ) :
    let X := y
    let Y := x * y * x⁻¹
    let Z := x ^ 2 * y * (x ^ 2)⁻¹
    let D := x ^ 3 * y * (x ^ 3)⁻¹
    let A := fun k : ℤ ↦ Z ^ (-k) * Y * Z ^ k
    let L := fun k : ℤ ↦ Z ^ (-k) * Y ^ (-k) * X * Y ^ (k + 1) * Z ^ (k + 1)
    D⁻¹ * L i * D = L (i - 1) ∧
      D⁻¹ * A i * D = L (i - 1) * A (i + 1) * (L i)⁻¹ := by
  intro X Y Z D A L
  have hYi : x * y ^ i * x⁻¹ = Y ^ i := conj_zpow x y i
  have hZi : x ^ 2 * y ^ i * (x ^ 2)⁻¹ = Z ^ i := conj_zpow (x ^ 2) y i
  let u := x * y ^ i
  have hbase := norm_base_identities h5 u y
  dsimp only at hbase
  rcases hbase with ⟨hb1, hb2⟩
  have hu1 : u * y * u⁻¹ = Y := by
    dsimp only [u, Y]
    group
  have hu2 : u ^ 2 * y * (u ^ 2)⁻¹ = Y ^ i * Z * (Y ^ i)⁻¹ := by
    calc
      u ^ 2 * y * (u ^ 2)⁻¹ = (x * y ^ i * x⁻¹) * Z * (x * y ^ i * x⁻¹)⁻¹ := by
        rw [pow2_expand u]
        dsimp only [u, Z]
        group
      _ = Y ^ i * Z * (Y ^ i)⁻¹ := by rw [hYi]
  have hu3 : u ^ 3 * y * (u ^ 3)⁻¹ = Y ^ i * Z ^ i * D * (Z ^ i)⁻¹ * (Y ^ i)⁻¹ := by
    calc
      u ^ 3 * y * (u ^ 3)⁻¹
          = (x * y ^ i * x⁻¹) * (x ^ 2 * y ^ i * (x ^ 2)⁻¹) * D *
              (x ^ 2 * y ^ i * (x ^ 2)⁻¹)⁻¹ * (x * y ^ i * x⁻¹)⁻¹ := by
        rw [pow3_expand u]
        dsimp only [u, D]
        group
      _ = Y ^ i * Z ^ i * D * (Z ^ i)⁻¹ * (Y ^ i)⁻¹ := by rw [hYi, hZi]
  rw [hu1, hu2, hu3] at hb1 hb2
  constructor
  · calc
      D⁻¹ * L i * D
          = (Z ^ i)⁻¹ * (Y ^ i)⁻¹ *
              ((Y ^ i * Z ^ i * D * (Z ^ i)⁻¹ * (Y ^ i)⁻¹)⁻¹ *
                (y * Y * (Y ^ i * Z * (Y ^ i)⁻¹)) *
                (Y ^ i * Z ^ i * D * (Z ^ i)⁻¹ * (Y ^ i)⁻¹)) *
              Y ^ i * Z ^ i := by
        dsimp only [L, X]
        group
      _ = (Z ^ i)⁻¹ * (Y ^ i)⁻¹ * ((Y ^ i * Z * (Y ^ i)⁻¹) * Y * y) * Y ^ i * Z ^ i := by
        rw [hb1]
      _ = L (i - 1) := by
        dsimp only [L, X]
        group
  · calc
      D⁻¹ * A i * D
          = (Z ^ i)⁻¹ * (Y ^ i)⁻¹ *
              ((Y ^ i * Z ^ i * D * (Z ^ i)⁻¹ * (Y ^ i)⁻¹)⁻¹ * Y *
                (Y ^ i * Z ^ i * D * (Z ^ i)⁻¹ * (Y ^ i)⁻¹)) *
              Y ^ i * Z ^ i := by
        dsimp only [A]
        group
      _ = (Z ^ i)⁻¹ * (Y ^ i)⁻¹ *
            (((Y ^ i * Z * (Y ^ i)⁻¹) * Y * y) *
              ((Y ^ i * Z * (Y ^ i)⁻¹)⁻¹ * Y * (Y ^ i * Z * (Y ^ i)⁻¹)) *
              (y * Y * (Y ^ i * Z * (Y ^ i)⁻¹))⁻¹) *
            Y ^ i * Z ^ i := by
        rw [hb2]
      _ = L (i - 1) * A (i + 1) * (L i)⁻¹ := by
        dsimp only [L, A, X]
        group

/-- Midpoint identities for the counter-rotating orbit elements `(T, P, Q)` in every group of
exponent dividing `5`: `Q * P = Y = x * y * x⁻¹`, and `P⁻¹` is the group-theoretic midpoint
between `D = x³ y x⁻³` and `E = x⁴ y x⁻⁴` (`P⁻¹ * D⁻¹ * P⁻¹ = E`). -/
theorem counter_rotating_midpoint_identities {G : Type*} [Group G] (h5 : ∀ g : G, g ^ 5 = 1)
    (x y : G) :
    let X := y
    let Y := x * y * x⁻¹
    let Z := x ^ 2 * y * (x ^ 2)⁻¹
    let D := x ^ 3 * y * (x ^ 3)⁻¹
    let E := x ^ 4 * y * (x ^ 4)⁻¹
    let T := (X * Y * Z * D ^ 2) ^ 3
    let P := T * D⁻¹
    let Q := Y * D * T⁻¹
    Q * P = Y ∧ P⁻¹ * D⁻¹ * P⁻¹ = E := by
  intro X Y Z D E T P Q
  have hQP : Q * P = Y := by
    dsimp only [Q, P]
    group
  have hT2 : T ^ 2 = X * Y * Z * D ^ 2 := by
    calc
      T ^ 2 = (X * Y * Z * D ^ 2) ^ 5 * (X * Y * Z * D ^ 2) := by
        dsimp only [T]
        simp only [pow_succ, pow_zero]
        group
      _ = 1 * (X * Y * Z * D ^ 2) := by rw [h5]
      _ = X * Y * Z * D ^ 2 := one_mul _
  have hN1 : X * Y * Z * D * E = 1 := by
    calc
      X * Y * Z * D * E = (y * x) ^ 5 * (x ^ 5)⁻¹ := by
        dsimp only [X, Y, Z, D, E]
        simp only [pow_succ, pow_zero]
        group
      _ = 1 * 1⁻¹ := by rw [h5 (y * x), h5 x]
      _ = 1 := by group
  have hinvN : E⁻¹ = X * Y * Z * D := by
    calc
      E⁻¹ = (X * Y * Z * D * E)⁻¹ * (X * Y * Z * D) := by group
      _ = 1⁻¹ * (X * Y * Z * D) := by rw [hN1]
      _ = X * Y * Z * D := by group
  have hmid : P⁻¹ * D⁻¹ * P⁻¹ = E := by
    have hPinv : P⁻¹ * D⁻¹ * P⁻¹ = D * (T ^ 2)⁻¹ := by
      dsimp only [P]
      simp only [pow_succ, pow_zero]
      group
    rw [hPinv, hT2]
    calc
      D * (X * Y * Z * D ^ 2)⁻¹ = (X * Y * Z * D)⁻¹ := by
        simp only [pow_succ, pow_zero]
        group
      _ = (E⁻¹)⁻¹ := by rw [hinvN]
      _ = E := inv_inv _
  exact ⟨hQP, hmid⟩

/-- Exact counter-rotating five-squares equivalence for `J₂` in every group of exponent dividing
`5`: `evalWord x y j2Word = 1` iff `∏_{j ∈ [0,2,4,1,3]} (P_j Q_j)² = 1` where
`P_j = T^j P T⁻^j` and `Q_j = T⁻^j Q T^j` rotate in opposite directions. -/
theorem j2Word_eq_one_iff_counter_rotating_squares {G : Type*} [Group G]
    (h5 : ∀ g : G, g ^ 5 = 1) (x y : G) :
    let X := y
    let Y := x * y * x⁻¹
    let Z := x ^ 2 * y * (x ^ 2)⁻¹
    let D := x ^ 3 * y * (x ^ 3)⁻¹
    let T := (X * Y * Z * D ^ 2) ^ 3
    let P := T * D⁻¹
    let Q := Y * D * T⁻¹
    let S := fun i : ℕ ↦ ((T ^ i * P * (T ^ i)⁻¹) * ((T ^ i)⁻¹ * Q * T ^ i)) ^ 2
    evalWord x y j2Word = 1 ↔ S 0 * S 2 * S 4 * S 1 * S 3 = 1 := by
  intro X Y Z D T P Q S
  let A : ℤ → G := fun k ↦ Z ^ (-k) * Y * Z ^ k
  let L : ℤ → G := fun k ↦ Z ^ (-k) * Y ^ (-k) * X * Y ^ (k + 1) * Z ^ (k + 1)
  let V : ℤ → G := fun k ↦ T ^ k * D ^ (-k)
  let Gseq : ℤ → G := fun k ↦ V k * A k * (V (k + 1))⁻¹
  have hz5 : ∀ g : G, g ^ (5 : ℤ) = 1 := fun g ↦ by
    rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, zpow_natCast]
    exact h5 g
  have hT2 : T ^ 2 = L 0 * D ^ 2 := by
    have hL0 : L 0 = X * Y * Z := by
      dsimp only [L]
      group
    rw [hL0]
    calc
      T ^ 2 = (X * Y * Z * D ^ 2) ^ 5 * (X * Y * Z * D ^ 2) := by
        dsimp only [T]
        simp only [pow_succ, pow_zero]
        group
      _ = 1 * (X * Y * Z * D ^ 2) := by rw [h5]
      _ = X * Y * Z * D ^ 2 := one_mul _
  have hL0_z : L 0 = T ^ (2 : ℤ) * D ^ (-2 : ℤ) := by
    have h2T : T ^ (2 : ℤ) = T ^ 2 := zpow_natCast T 2
    have h2D : D ^ (-2 : ℤ) = (D ^ 2)⁻¹ := by
      rw [zpow_neg]
      exact congrArg Inv.inv (zpow_natCast D 2)
    rw [h2T, h2D, hT2]
    simp only [pow_succ, pow_zero]
    group
  have hL_step : ∀ k : ℤ, L k = D * L (k - 1) * D⁻¹ := by
    intro k
    have hr := (shear_recurrences h5 x y k).1
    dsimp only at hr
    change D⁻¹ * L k * D = L (k - 1) at hr
    calc
      L k = D * (D⁻¹ * L k * D) * D⁻¹ := by group
      _ = D * L (k - 1) * D⁻¹ := by rw [hr]
  have hL_pow : ∀ n : ℕ, L (n : ℤ) = D ^ (n : ℤ) * L 0 * D ^ (-(n : ℤ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hs := hL_step ((n : ℤ) + 1)
      have hsub : ((n : ℤ) + 1) - 1 = (n : ℤ) := by omega
      rw [hsub, ih] at hs
      push_cast
      rw [hs]
      group
  have hL_V : ∀ n : ℕ, L (n : ℤ) = (V (n : ℤ))⁻¹ * V ((n : ℤ) + 2) := by
    intro n
    rw [hL_pow n, hL0_z]
    dsimp only [V]
    group
  have hG_step : ∀ n : ℕ, Gseq ((n : ℤ) + 1) = T⁻¹ * Gseq (n : ℤ) * T := by
    intro n
    have hr := (shear_recurrences h5 x y (n : ℤ)).2
    dsimp only at hr
    change D⁻¹ * A (n : ℤ) * D = L ((n : ℤ) - 1) * A ((n : ℤ) + 1) * (L (n : ℤ))⁻¹ at hr
    have hAn1 : A ((n : ℤ) + 1) = (L ((n : ℤ) - 1))⁻¹ * D⁻¹ * A (n : ℤ) * D * L (n : ℤ) := by
      calc
        A ((n : ℤ) + 1) = (L ((n : ℤ) - 1))⁻¹ * (L ((n : ℤ) - 1) * A ((n : ℤ) + 1) *
            (L (n : ℤ))⁻¹) * L (n : ℤ) := by group
        _ = (L ((n : ℤ) - 1))⁻¹ * (D⁻¹ * A (n : ℤ) * D) * L (n : ℤ) := by rw [← hr]
        _ = (L ((n : ℤ) - 1))⁻¹ * D⁻¹ * A (n : ℤ) * D * L (n : ℤ) := by group
    have hr1 := (shear_recurrences h5 x y (n : ℤ)).1
    dsimp only at hr1
    have hLprev : L ((n : ℤ) - 1) = D⁻¹ * L (n : ℤ) * D := hr1.symm
    have hLn := hL_V n
    dsimp only [Gseq]
    rw [hAn1, hLprev, hLn]
    dsimp only [V]
    group
  have hG0 : Gseq 0 = Q := by
    dsimp only [Gseq, V, A, Q]
    group
  have hG_pow : ∀ n : ℕ, Gseq (n : ℤ) = (T ^ n)⁻¹ * Q * T ^ n := by
    intro n
    induction n with
    | zero => simpa using hG0
    | succ n ih =>
      push_cast
      rw [hG_step n, ih]
      group
  have hVA : ∀ n : ℕ,
      V ((n : ℤ) + 1) * A (n : ℤ) ^ 2 * (V ((n : ℤ) + 1))⁻¹ = S n := by
    intro n
    have hsq :
        V ((n : ℤ) + 1) * A (n : ℤ) ^ 2 * (V ((n : ℤ) + 1))⁻¹ =
          (V ((n : ℤ) + 1) * A (n : ℤ) * (V ((n : ℤ) + 1))⁻¹) ^ 2 := by
      simp only [pow_succ, pow_zero]
      group
    have hsplit :
        V ((n : ℤ) + 1) * A (n : ℤ) * (V ((n : ℤ) + 1))⁻¹ =
          (V ((n : ℤ) + 1) * (V (n : ℤ))⁻¹) * Gseq (n : ℤ) := by
      dsimp only [Gseq]
      group
    have hVP : V ((n : ℤ) + 1) * (V (n : ℤ))⁻¹ = T ^ n * P * (T ^ n)⁻¹ := by
      dsimp only [V, P]
      rw [zpow_add_one, zpow_natCast]
      group
    rw [hsq, hsplit, hVP, hG_pow n]
  have hV5 : V 5 = 1 := by
    dsimp only [V]
    rw [zpow_neg, hz5 T, hz5 D]
    simp
  have hV6 : V 6 = V 1 := by
    calc
      V 6 = T ^ (5 : ℤ) * V 1 * (D ^ (5 : ℤ))⁻¹ := by
        dsimp only [V]
        group
      _ = 1 * V 1 * 1⁻¹ := by rw [hz5 T, hz5 D]
      _ = V 1 := by group
  have heq3 :
      (evalWord x y j2Word)⁻¹ =
        (L 0 * A 1 ^ 2) * (L 2 * A 3 ^ 2) * (L 4 * A 0 ^ 2) *
          (L 1 * A 2 ^ 2) * (L 3 * A 4 ^ 2) := by
    have hj2 := j2Word_eq_five_conjugates_of_pow_five x y (h5 y)
    dsimp only at hj2
    have hY3 : ∀ j : ℕ, x * y ^ (3 * j) * x⁻¹ = Y ^ (3 * j) := by
      intro j
      dsimp only [Y]
      induction j with
      | zero => simp
      | succ j ih =>
        have hmul : 3 * (j + 1) = 3 * j + 3 := by omega
        rw [hmul, pow_add, pow_add, ← ih, pow3_expand (x * y * x⁻¹)]
        group
    have hcg : ∀ j : ℕ,
        (y⁻¹ ^ j * x * y ^ (3 * j)) * (x * y * x⁻¹ * y⁻¹) * (y⁻¹ ^ j * x * y ^ (3 * j))⁻¹ =
          X⁻¹ ^ j * Y ^ (3 * j) * Z * Y⁻¹ * (Y ^ (3 * j))⁻¹ * (X⁻¹ ^ j)⁻¹ := by
      intro j
      have hyj := hY3 j
      calc
        (y⁻¹ ^ j * x * y ^ (3 * j)) * (x * y * x⁻¹ * y⁻¹) * (y⁻¹ ^ j * x * y ^ (3 * j))⁻¹
            = X⁻¹ ^ j * (x * y ^ (3 * j) * x⁻¹) * Z * Y⁻¹ *
                (x * y ^ (3 * j) * x⁻¹)⁻¹ * (X⁻¹ ^ j)⁻¹ := by
          dsimp only [X, Y, Z]
          group
        _ = X⁻¹ ^ j * Y ^ (3 * j) * Z * Y⁻¹ * (Y ^ (3 * j))⁻¹ * (X⁻¹ ^ j)⁻¹ := by rw [hyj]
    rw [hj2, hcg 0, hcg 1, hcg 2, hcg 3, hcg 4]
    have hY5 : Y ^ 5 = 1 := h5 Y
    have hZ5 : Z ^ 5 = 1 := h5 Z
    have hc0 : ((X⁻¹ ^ 0 * Y ^ (3 * 0) * Z * Y⁻¹ * (Y ^ (3 * 0))⁻¹ * (X⁻¹ ^ 0)⁻¹))⁻¹ =
        Y * Z⁻¹ := by group
    have hc1 : ((X⁻¹ ^ 1 * Y ^ (3 * 1) * Z * Y⁻¹ * (Y ^ (3 * 1))⁻¹ * (X⁻¹ ^ 1)⁻¹))⁻¹ =
        X⁻¹ * Y⁻¹ * Z⁻¹ * Y ^ 2 * X := by
      calc
        ((X⁻¹ ^ 1 * Y ^ (3 * 1) * Z * Y⁻¹ * (Y ^ (3 * 1))⁻¹ * (X⁻¹ ^ 1)⁻¹))⁻¹
            = X⁻¹ * (Y ^ 5 * Y⁻¹) * Z⁻¹ * ((Y ^ 5)⁻¹ * Y ^ 2) * X := by group
        _ = X⁻¹ * Y⁻¹ * Z⁻¹ * Y ^ 2 * X := by
          rw [hY5]
          group
    have hc2 : ((X⁻¹ ^ 2 * Y ^ (3 * 2) * Z * Y⁻¹ * (Y ^ (3 * 2))⁻¹ * (X⁻¹ ^ 2)⁻¹))⁻¹ =
        (X ^ 2)⁻¹ * Y ^ 2 * Z⁻¹ * Y⁻¹ * X ^ 2 := by
      calc
        ((X⁻¹ ^ 2 * Y ^ (3 * 2) * Z * Y⁻¹ * (Y ^ (3 * 2))⁻¹ * (X⁻¹ ^ 2)⁻¹))⁻¹
            = (X ^ 2)⁻¹ * (Y ^ 5 * Y ^ 2) * Z⁻¹ * ((Y ^ 5)⁻¹ * Y⁻¹) * X ^ 2 := by group
        _ = (X ^ 2)⁻¹ * Y ^ 2 * Z⁻¹ * Y⁻¹ * X ^ 2 := by
          rw [hY5]
          group
    have hc3 : ((X⁻¹ ^ 3 * Y ^ (3 * 3) * Z * Y⁻¹ * (Y ^ (3 * 3))⁻¹ * (X⁻¹ ^ 3)⁻¹))⁻¹ =
        X ^ 2 * Z⁻¹ * Y * (X ^ 2)⁻¹ := by
      calc
        ((X⁻¹ ^ 3 * Y ^ (3 * 3) * Z * Y⁻¹ * (Y ^ (3 * 3))⁻¹ * (X⁻¹ ^ 3)⁻¹))⁻¹
            = ((X ^ 5)⁻¹ * X ^ 2) * (Y ^ 5 * Y ^ 5) * Z⁻¹ *
                ((Y ^ 5)⁻¹ * (Y ^ 5)⁻¹ * Y) * ((X ^ 5)⁻¹ * X ^ 2)⁻¹ := by group
        _ = X ^ 2 * Z⁻¹ * Y * (X ^ 2)⁻¹ := by
          rw [h5 X, hY5]
          group
    have hc4 : ((X⁻¹ ^ 4 * Y ^ (3 * 4) * Z * Y⁻¹ * (Y ^ (3 * 4))⁻¹ * (X⁻¹ ^ 4)⁻¹))⁻¹ =
        X * (Y ^ 2)⁻¹ * Z⁻¹ * (Y ^ 2)⁻¹ * X⁻¹ := by
      calc
        ((X⁻¹ ^ 4 * Y ^ (3 * 4) * Z * Y⁻¹ * (Y ^ (3 * 4))⁻¹ * (X⁻¹ ^ 4)⁻¹))⁻¹
            = ((X ^ 5)⁻¹ * X) * (Y ^ 5 * Y ^ 5 * Y ^ 5 * (Y ^ 2)⁻¹) * Z⁻¹ *
                ((Y ^ 5)⁻¹ * (Y ^ 5)⁻¹ * (Y ^ 2)⁻¹) * ((X ^ 5)⁻¹ * X)⁻¹ := by group
        _ = X * (Y ^ 2)⁻¹ * Z⁻¹ * (Y ^ 2)⁻¹ * X⁻¹ := by
          rw [h5 X, hY5]
          group
    have hA_sq : ∀ k : ℤ, A k ^ 2 = Z ^ (-k) * Y ^ 2 * Z ^ k := fun k ↦ by
      dsimp only [A]
      rw [sq, sq]
      group
    have hb0 : L 0 * A 1 ^ 2 = X * (Y ^ 2)⁻¹ * Z := by
      calc
        L 0 * A 1 ^ 2 = X * (Y ^ (5 : ℤ) * (Y ^ 2)⁻¹) * Z := by
          rw [hA_sq]
          dsimp only [L]
          group
        _ = X * (Y ^ 2)⁻¹ * Z := by
          rw [hz5 Y]
          group
    have hb2 : L 2 * A 3 ^ 2 = (Z ^ 2)⁻¹ * (Y ^ 2)⁻¹ * X * (Z ^ 2)⁻¹ := by
      calc
        L 2 * A 3 ^ 2 = (Z ^ 2)⁻¹ * (Y ^ 2)⁻¹ * X * Y ^ (5 : ℤ) * (Z ^ (5 : ℤ) * (Z ^ 2)⁻¹) := by
          rw [hA_sq]
          dsimp only [L]
          group
        _ = (Z ^ 2)⁻¹ * (Y ^ 2)⁻¹ * X * (Z ^ 2)⁻¹ := by
          rw [hz5 Y, hz5 Z]
          group
    have hb4 : L 4 * A 0 ^ 2 = Z * Y * X * Y ^ 2 := by
      calc
        L 4 * A 0 ^ 2 = ((Z ^ (5 : ℤ))⁻¹ * Z) * ((Y ^ (5 : ℤ))⁻¹ * Y) * X *
            Y ^ (5 : ℤ) * Z ^ (5 : ℤ) * Y ^ 2 := by
          rw [hA_sq]
          dsimp only [L]
          group
        _ = Z * Y * X * Y ^ 2 := by
          rw [hz5 Y, hz5 Z]
          group
    have hb1 : L 1 * A 2 ^ 2 = Z⁻¹ * Y⁻¹ * X * Y⁻¹ * Z ^ 2 := by
      calc
        L 1 * A 2 ^ 2 = Z⁻¹ * Y⁻¹ * X * (Y ^ (5 : ℤ) * Y⁻¹) * Z ^ 2 := by
          rw [hA_sq]
          dsimp only [L]
          group
        _ = Z⁻¹ * Y⁻¹ * X * Y⁻¹ * Z ^ 2 := by
          rw [hz5 Y]
          group
    have hb3 : L 3 * A 4 ^ 2 = Z ^ 2 * Y ^ 2 * X * Y * Z⁻¹ := by
      calc
        L 3 * A 4 ^ 2 = ((Z ^ (5 : ℤ))⁻¹ * Z ^ 2) * ((Y ^ (5 : ℤ))⁻¹ * Y ^ 2) * X *
            (Y ^ (5 : ℤ) * Y) * (Z ^ (5 : ℤ) * Z⁻¹) := by
          rw [hA_sq]
          dsimp only [L]
          group
        _ = Z ^ 2 * Y ^ 2 * X * Y * Z⁻¹ := by
          rw [hz5 Y, hz5 Z]
          group
    have hinv5 : ∀ u₀ u₁ u₂ u₃ u₄ : G,
        (u₀ * u₁ * u₂ * u₃ * u₄)⁻¹ = u₄⁻¹ * u₃⁻¹ * u₂⁻¹ * u₁⁻¹ * u₀⁻¹ := by
      intros
      group
    rw [hinv5, hc0, hc1, hc2, hc3, hc4, hb0, hb2, hb4, hb1, hb3]
    have hXbridge : (X ^ 2)⁻¹ * (X ^ 2)⁻¹ = (X ^ 5)⁻¹ * X := by group
    have hZbridge : Z ^ 2 * Z ^ 2 = Z ^ 5 * Z⁻¹ := by group
    calc
      (X * (Y ^ 2)⁻¹ * Z⁻¹ * (Y ^ 2)⁻¹ * X⁻¹) * (X ^ 2 * Z⁻¹ * Y * (X ^ 2)⁻¹) *
          ((X ^ 2)⁻¹ * Y ^ 2 * Z⁻¹ * Y⁻¹ * X ^ 2) * (X⁻¹ * Y⁻¹ * Z⁻¹ * Y ^ 2 * X) * (Y * Z⁻¹)
          = X * (Y ^ 2)⁻¹ * Z⁻¹ * (Y ^ 2)⁻¹ * X * Z⁻¹ * Y * ((X ^ 2)⁻¹ * (X ^ 2)⁻¹) *
              Y ^ 2 * Z⁻¹ * Y⁻¹ * X * Y⁻¹ * Z⁻¹ * Y ^ 2 * X * Y * Z⁻¹ := by
        group
      _ = X * (Y ^ 2)⁻¹ * Z⁻¹ * (Y ^ 2)⁻¹ * X * Z⁻¹ * Y * X *
            Y ^ 2 * Z⁻¹ * Y⁻¹ * X * Y⁻¹ * (Z ^ 5 * Z⁻¹) * Y ^ 2 * X * Y * Z⁻¹ := by
        rw [hXbridge, h5 X, hZ5]
        group
      _ = (X * (Y ^ 2)⁻¹ * Z) * ((Z ^ 2)⁻¹ * (Y ^ 2)⁻¹ * X * (Z ^ 2)⁻¹) *
            (Z * Y * X * Y ^ 2) * (Z⁻¹ * Y⁻¹ * X * Y⁻¹ * Z ^ 2) *
            (Z ^ 2 * Y ^ 2 * X * Y * Z⁻¹) := by
        rw [← hZbridge]
        group
  have heq4 :
      (L 0 * A 1 ^ 2) * (L 2 * A 3 ^ 2) * (L 4 * A 0 ^ 2) *
          (L 1 * A 2 ^ 2) * (L 3 * A 4 ^ 2) =
        S 1 * S 3 * S 0 * S 2 * S 4 := by
    have hL0 := hL_V 0
    have hL1 := hL_V 1
    have hL2 := hL_V 2
    have hL3 := hL_V 3
    have hL4 := hL_V 4
    norm_num at hL0 hL1 hL2 hL3 hL4
    have hV0 : V 0 = 1 := by simp [V]
    rw [hV0] at hL0
    rw [hV5] at hL3
    rw [hV6] at hL4
    rw [hL0, hL1, hL2, hL3, hL4]
    have hS0 := hVA 0
    have hS1 := hVA 1
    have hS2 := hVA 2
    have hS3 := hVA 3
    have hS4 := hVA 4
    norm_num at hS0 hS1 hS2 hS3 hS4
    rw [hV5] at hS4
    rw [← hS1, ← hS3, ← hS0, ← hS2, ← hS4]
    group
  have hinv_eq : (evalWord x y j2Word)⁻¹ = S 1 * S 3 * S 0 * S 2 * S 4 :=
    heq3.trans heq4
  have hrot : S 1 * S 3 * S 0 * S 2 * S 4 = 1 ↔ S 0 * S 2 * S 4 * S 1 * S 3 = 1 := by
    constructor <;> intro hr
    · calc
        S 0 * S 2 * S 4 * S 1 * S 3 =
            (S 1 * S 3)⁻¹ * (S 1 * S 3 * S 0 * S 2 * S 4) * (S 1 * S 3) := by group
        _ = (S 1 * S 3)⁻¹ * 1 * (S 1 * S 3) := by rw [hr]
        _ = 1 := by group
    · calc
        S 1 * S 3 * S 0 * S 2 * S 4 =
            (S 1 * S 3) * (S 0 * S 2 * S 4 * S 1 * S 3) * (S 1 * S 3)⁻¹ := by group
        _ = (S 1 * S 3) * 1 * (S 1 * S 3)⁻¹ := by rw [hr]
        _ = 1 := by group
  rw [← inv_eq_one, hinv_eq, hrot]

/-- 1-Spinal `Aut(T₅)` wreath-recursion collapse: in the semidirect wreath action of the 5-cycle
shift `a` on 5-tuples `f : Fin 5 → G`, the 0-th coordinate of `(b * a) ^ 5` is
`f 0 * f 1 * f 2 * f 3 * f 4`; hence if the 4 finitary coordinates multiply to `1` and
`(b * a) ^ 5 = 1` (already an element of `G₂` and `L₁₆`), the spinal coordinate `f 4` must equal
`1`. -/
theorem spinal_wreath_ba_pow_five_collapse {G : Type*} [Group G] (f : Fin 5 → G)
    (hfin : f 0 * f 1 * f 2 * f 3 = 1)
    (hba5 : ∀ i : Fin 5, f i * f (i + 1) * f (i + 2) * f (i + 3) * f (i + 4) = 1) :
    f 4 = 1 := by
  have h0 := hba5 0
  have hidx : (0 + 1 : Fin 5) = 1 ∧ (0 + 2 : Fin 5) = 2 ∧ (0 + 3 : Fin 5) = 3 ∧
      (0 + 4 : Fin 5) = 4 := by decide
  rw [hidx.1, hidx.2.1, hidx.2.2.1, hidx.2.2.2, hfin, one_mul] at h0
  exact h0

end BurnsideFrontier

#print axioms BurnsideFrontier.lcs_quotient_eq_of_stabilize
#print axioms BurnsideFrontier.lcs_le_sup_of_stabilize
#print axioms BurnsideFrontier.mem_sup_lcs_all_degrees
#print axioms BurnsideFrontier.normalClosure_fifth_powers_all_degrees
#print axioms BurnsideFrontier.length_freeRed_le
#print axioms BurnsideFrontier.conjFifthWord_length
#print axioms BurnsideFrontier.evalWord_conjFifthProd_eq_one
#print axioms BurnsideFrontier.total_conjugated_length_ge_of_magnus_remainder
#print axioms BurnsideFrontier.bounded_roots_force_conjugator_or_count_growth
#print axioms BurnsideFrontier.bounded_roots_and_count_force_conjugator_growth
#print axioms BurnsideFrontier.cross_turn_sum_ne_zero
#print axioms BurnsideFrontier.trivalent_turn_singleton_and_pairs
#print axioms BurnsideFrontier.three_singleton_spoke_not_cancel
#print axioms BurnsideFrontier.disk_gauss_bonnet_master
#print axioms BurnsideFrontier.interior_face_curvature_le_zero
#print axioms BurnsideFrontier.multi_exterior_face_curvature_le_zero
#print axioms BurnsideFrontier.single_exterior_ge_six_curvature_le_zero
#print axioms BurnsideFrontier.disk_diagram_two_five_edge_boundary_faces
#print axioms BurnsideFrontier.j2Word_hall_petresco_in_Z_star_C5
#print axioms BurnsideFrontier.j2Word_eq_one_iff_double_commutator
#print axioms BurnsideFrontier.j2Word_three_element_cocycle_form
#print axioms BurnsideFrontier.counter_rotating_midpoint_identities
#print axioms BurnsideFrontier.j2Word_eq_one_iff_counter_rotating_squares
#print axioms BurnsideFrontier.spinal_wreath_ba_pow_five_collapse
