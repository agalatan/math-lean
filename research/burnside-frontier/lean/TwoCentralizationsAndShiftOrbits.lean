-- gemini-6135, #332
import Mathlib.Algebra.Group.Commutator
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import FourHitsAndSubnormalClassTwo

/-!
Pure-Mathlib Lean 4 formalization for `research/burnside-frontier` (#332, Refs #48, #255, #294,
#302, #314), importing **only** Mathlib and `FourHitsAndSubnormalClassTwo.lean` (`0` `sorry`,
`0` `native_decide`, `0` warnings, standard axioms only):

1. **Two-Operator Legendre Norm Calculus, Second-Derived Commutation (`[U'', V''] = 1`), and
   Perfect Commutator Subgroup Theorem (`ThreeShifts.md` §§3, 6):**
   - `exponent_five_mixed_norm_sq_mul_sq`: Commuting order-`5` additive endomorphisms `α, β` on a
     `5`-torsion abelian group `V` whose mixed operators `α^i ∘ β^j` have vanishing `5`-term norms
     satisfy `(α - 1)² (β - 1)² = 0`.
   - `exponent_five_triple_diff_mem_sq_diff_span` & `exponent_five_diff_span_eq_sq_diff_span`:
     For any group `A` acting by additive endomorphisms on a `5`-torsion abelian group `W`, every
     triple difference `(ρ a - 1)(ρ b - 1)(ρ c - 1)(w)` lies in the span of square-differences
     `(ρ g - 1)²(x)`; hence if single differences span `W`, square-differences span `W`.
   - `exponent_five_second_derived_comm_on_abelian_trivial`: In any group `G` of exponent dividing
     `5`, if `U, V` normalize an abelian subgroup `L ≤ G` with `⁅U, V⁆ ≤ L`, then
     `⁅⁅⁅U, U⁆, ⁅U, U⁆⁆, ⁅⁅V, V⁆, ⁅V, V⁆⁆⁆ = ⊥`.
   - `exponent_five_perfect_commutator_perfect`: If `U, V ≤ G` are perfect (`⁅U, U⁆ = U`,
     `⁅V, V⁆ = V`) in exponent `5`, then `⁅U, V⁆` is perfect (`⁅⁅U, V⁆, ⁅U, V⁆⁆ = ⁅U, V⁆`).

2. **Commuting-Translate `2`-Engel Theorem & Two Centralizations Force All Five
   (`ConjugationTests.md` §2):**
   - `commuting_translate_two_engel`: Pure-Mathlib proof of `CommutingShifts.engel` (`D` commuting
     with `t⁻¹ D t` in exponent `5` is `2`-Engel, hence class `≤ 2`).
   - `exponent_five_two_centralizations_consec`, `exponent_five_two_centralizations_all_five`, and
     `exponent_five_centralizer_conjugators_malcev_closed`.

3. **Three-Point Pentagon Stabilizers & Three Shifts of a Perfect Subgroup (`ThreeShifts.md`,
   `#302`, `TS302.1` & `TS302.3`):**
   - `exponent_five_three_point_stab_derived_five`: In any action of an exponent-`5` group `G`,
     the `5`-point pentagon stabilizer `W` is normal in every `3`-point stabilizer `M_{i,j}`
     (`i ≠ j`), with `derivedSeriesStep 5 M_{i,j} ≤ W`.
   - `exponent_five_three_shifts_derived_five_le`, `exponent_five_three_shifts_generate_five`,
     `exponent_five_adjacent_residual_three_shifts`, and
     `exponent_five_iterated_shift_comm_three_shifts`.

4. **B. H. Neumann's Infinite-Index Coset Theorem & Involution Fixed-Point Projection
   (`ConjugationTests.md` §3):**
   - `neumann_infinite_index_cosets_not_univ`: In *any* group `G`, if finitely many left cosets
     `g_i • D_i` cover `G`, at least one `D_i` has finite index (`(D_i).FiniteIndex`).
   - `exponent_five_involution_fix_proj`: In exponent `5`, `g * (g⁻¹ * θ g) ^ 3` is fixed by any
     involutive endomorphism `θ` (`θ (θ x) = x`).

5. **Forward Reflection Equations, FC Normal-Closure Finiteness, and `ShiftOrbits.md` Reductions
   (`#48`, `#314`):**
   - `reflection_forward_iff_comm_hk` & `reflection_km1_iff_comm_gd`: Exact equivalence of
     `I(m⁻¹, m^k n) = 1` with `Commute A h_k` for all `k : ℤ`, and with `Commute A (g^d)` at
     `k = -1` under `I(m, n) = 1` in exponent `5`.
   - `fc_element_normalClosure_finite`, `finiteness_of_mn_inv_centralizer_finiteIndex` (`P6`
     collapse reduction), `finiteness_of_commute_forwardA_mp2` (`k = +1`, `k = -2`, and `Q8`
     collapse reduction), and `infinite_simple_residual_centralizer_contradiction`.
-/

namespace BurnsideFrontier

open scoped commutatorElement

/-! ## Section 1: Two-Operator Legendre Norm Calculus & Perfect Commutators (`ThreeShifts` §§3,6) -/

/-- Additive difference operator `(f - 1)(v) = f v - v`. -/
def addDiff {V : Type*} [AddCommGroup V] (f : V →+ V) : V →+ V where
  toFun v := f v - v
  map_zero' := by simp
  map_add' x y := by simp only [map_add]; abel

/-- Additive square-difference operator `(f - 1)²(v) = f(f v) - 2 f v + v`. -/
def addSqDiff {V : Type*} [AddCommGroup V] (f : V →+ V) : V →+ V where
  toFun v := f (f v) - (f v + f v) + v
  map_zero' := by simp
  map_add' x y := by simp only [map_add]; abel

/-- Iteration `f^n` of an additive endomorphism `f : V →+ V` as an `AddMonoidHom`. -/
def homIter {V : Type*} [AddCommGroup V] (f : V →+ V) : ℕ → (V →+ V)
  | 0 => AddMonoidHom.id V
  | n + 1 => f.comp (homIter f n)

/-- Additive `5`-term norm `v + f v + f² v + f³ v + f⁴ v`. -/
def addNormFive {V : Type*} [AddCommGroup V] (f : V →+ V) (v : V) : V :=
  v + f v + f (f v) + f (f (f v)) + f (f (f (f v)))

/-- Span of all square-differences `(ρ a - 1)²(w)` for an additive action `ρ : A → (W →+ W)`. -/
def sqDiffSpan {A W : Type*} [AddCommGroup W] (ρ : A → (W →+ W)) : AddSubgroup W :=
  AddSubgroup.closure {u : W | ∃ (a : A) (w : W), u = ρ a (ρ a w) - (ρ a w + ρ a w) + w}

section TwoOperatorCalculus

private lemma homIter_zero {V : Type*} [AddCommGroup V] (f : V →+ V) (v : V) :
    homIter f 0 v = v := rfl

private lemma homIter_succ {V : Type*} [AddCommGroup V] (f : V →+ V) (n : ℕ) (v : V) :
    homIter f (n + 1) v = f (homIter f n v) := rfl

private lemma homIter_add {V : Type*} [AddCommGroup V] (f : V →+ V) (m n : ℕ) (v : V) :
    homIter f (m + n) v = homIter f m (homIter f n v) := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    rw [Nat.succ_add, homIter_succ, homIter_succ, ih]

private lemma homIter_mod_five {V : Type*} [AddCommGroup V] (f : V →+ V)
    (hf5 : ∀ v, f (f (f (f (f v)))) = v) (n : ℕ) (v : V) :
    homIter f n v = homIter f (n % 5) v := by
  have h5 : ∀ x, homIter f 5 x = x := fun x ↦ hf5 x
  have hmul5 : ∀ q x, homIter f (5 * q) x = x := by
    intro q
    induction q with
    | zero => intro x; rfl
    | succ q ih =>
      intro x
      rw [Nat.mul_succ, add_comm, homIter_add, h5, ih]
  conv_lhs => rw [← Nat.mod_add_div n 5]
  rw [homIter_add, hmul5]

private lemma homIter_comm_one {V : Type*} [AddCommGroup V] (α β : V →+ V)
    (hcomm : ∀ v, α (β v) = β (α v)) (m : ℕ) (v : V) :
    homIter α m (β v) = β (homIter α m v) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [homIter_succ, ih, hcomm, homIter_succ]

private lemma homIter_comm {V : Type*} [AddCommGroup V] (α β : V →+ V)
    (hcomm : ∀ v, α (β v) = β (α v)) (m n : ℕ) (v : V) :
    homIter α m (homIter β n v) = homIter β n (homIter α m v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [homIter_succ, homIter_comm_one α β hcomm m, ih, homIter_succ]

private lemma homIter_comp_pow {V : Type*} [AddCommGroup V] (α β : V →+ V)
    (hcomm : ∀ v, α (β v) = β (α v)) (i j k : ℕ) (v : V) :
    homIter ((homIter α i).comp (homIter β j)) k v =
      homIter α (k * i) (homIter β (k * j) v) := by
  induction k with
  | zero => simp [homIter]
  | succ k ih =>
    rw [homIter_succ, AddMonoidHom.comp_apply, ih,
      ← homIter_comm α β hcomm (k * i) j, ← homIter_add β j (k * j),
      ← homIter_add α i (k * i)]
    have hi : i + k * i = (k + 1) * i := by rw [Nat.succ_mul, add_comm]
    have hj : j + k * j = (k + 1) * j := by rw [Nat.succ_mul, add_comm]
    rw [hi, hj]

private lemma five_torsion_sum {V : Type*} [AddCommGroup V] (h5 : ∀ v : V, (5 : ℕ) • v = 0)
    (v : V) : v + v + v + v + v = 0 := by
  have h := h5 v
  rw [show (5 : ℕ) = 4 + 1 from rfl, succ_nsmul,
    show (4 : ℕ) = 3 + 1 from rfl, succ_nsmul,
    show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul,
    show (2 : ℕ) = 1 + 1 from rfl, succ_nsmul, one_nsmul] at h
  exact h

private lemma five_torsion_eq_zero_of_four {V : Type*} [AddCommGroup V]
    (h5 : ∀ v : V, (5 : ℕ) • v = 0) {v : V} (h4 : v + v + v + v = 0) : v = 0 := by
  have h5v := five_torsion_sum h5 v
  calc v = (v + v + v + v + v) - (v + v + v + v) := by abel
    _ = 0 := by rw [h5v, h4, sub_zero]

private lemma five_torsion_eq_zero_of_two {V : Type*} [AddCommGroup V]
    (h5 : ∀ v : V, (5 : ℕ) • v = 0) {v : V} (h2 : v + v = 0) : v = 0 := by
  have h5v := five_torsion_sum h5 v
  calc v = (v + v + v + v + v) - (v + v) - (v + v) := by abel
    _ = 0 := by rw [h5v, h2, sub_zero, sub_zero]

private def legP {V : Type*} [AddCommGroup V] (f : V →+ V) : V →+ V where
  toFun v := homIter f 1 v - homIter f 2 v - homIter f 3 v + homIter f 4 v
  map_zero' := by simp [homIter]
  map_add' x y := by simp only [map_add]; abel

private def legR {V : Type*} [AddCommGroup V] (f : V →+ V) (v : V) : V :=
  -v + homIter f 1 v - homIter f 2 v + homIter f 3 v + homIter f 4 v

private lemma legR_legP_eq_two_sqDiff {V : Type*} [AddCommGroup V] (f : V →+ V)
    (hf5 : ∀ v, f (f (f (f (f v)))) = v) (v : V) :
    legR f (legP f v) = addSqDiff f v + addSqDiff f v := by
  dsimp [legR, legP, addSqDiff]
  simp only [map_add, map_sub, ← homIter_add]
  rw [homIter_mod_five f hf5 5, homIter_mod_five f hf5 6,
    homIter_mod_five f hf5 7, homIter_mod_five f hf5 8]
  change -(homIter f 1 v - homIter f 2 v - homIter f 3 v + homIter f 4 v) +
      (homIter f 2 v - homIter f 3 v - homIter f 4 v + homIter f 0 v) -
      (homIter f 3 v - homIter f 4 v - homIter f 0 v + homIter f 1 v) +
      (homIter f 4 v - homIter f 0 v - homIter f 1 v + homIter f 2 v) +
      (homIter f 0 v - homIter f 1 v - homIter f 2 v + homIter f 3 v) =
    (homIter f 2 v - (homIter f 1 v + homIter f 1 v) + homIter f 0 v) +
      (homIter f 2 v - (homIter f 1 v + homIter f 1 v) + homIter f 0 v)
  abel

/-- **Mixed Legendre Norm Identity (`(α - 1)² (β - 1)² = 0`)** (`ConjugationTests.md` §2,
`ThreeShifts.md` §3): If `α, β` are commuting order-`5` additive endomorphisms of a `5`-torsion
abelian group `V` such that every `α^i ∘ β^j` (`i, j ∈ Fin 5`) has vanishing `5`-term norm, then
`(α - 1)² ((β - 1)² v) = 0` for all `v : V`. -/
theorem exponent_five_mixed_norm_sq_mul_sq {V : Type*} [AddCommGroup V]
    (h5 : ∀ v : V, (5 : ℕ) • v = 0) (α β : V →+ V)
    (hcomm : ∀ v, α (β v) = β (α v))
    (hα5 : ∀ v, α (α (α (α (α v)))) = v)
    (hβ5 : ∀ v, β (β (β (β (β v)))) = v)
    (hnorm : ∀ (i j : Fin 5) (v : V),
      addNormFive ((homIter α i.1).comp (homIter β j.1)) v = 0)
    (v : V) :
    addSqDiff α (addSqDiff β v) = 0 := by
  have norm_eval : ∀ (i j : Fin 5),
      v + homIter α ((1 * i.1) % 5) (homIter β ((1 * j.1) % 5) v) +
        homIter α ((2 * i.1) % 5) (homIter β ((2 * j.1) % 5) v) +
        homIter α ((3 * i.1) % 5) (homIter β ((3 * j.1) % 5) v) +
        homIter α ((4 * i.1) % 5) (homIter β ((4 * j.1) % 5) v) = 0 := by
    intro i j
    have hn := hnorm i j v
    let γ := (homIter α i.1).comp (homIter β j.1)
    have hγ : addNormFive γ v =
        v + homIter γ 1 v + homIter γ 2 v + homIter γ 3 v + homIter γ 4 v := rfl
    rw [hγ, homIter_comp_pow α β hcomm i.1 j.1 1, homIter_comp_pow α β hcomm i.1 j.1 2,
      homIter_comp_pow α β hcomm i.1 j.1 3, homIter_comp_pow α β hcomm i.1 j.1 4,
      homIter_mod_five α hα5 (1 * i.1), homIter_mod_five β hβ5 (1 * j.1),
      homIter_mod_five α hα5 (2 * i.1), homIter_mod_five β hβ5 (2 * j.1),
      homIter_mod_five α hα5 (3 * i.1), homIter_mod_five β hβ5 (3 * j.1),
      homIter_mod_five α hα5 (4 * i.1), homIter_mod_five β hβ5 (4 * j.1)] at hn
    exact hn
  have n11 := norm_eval 1 1; have n12 := norm_eval 1 2
  have n13 := norm_eval 1 3; have n14 := norm_eval 1 4
  have n21 := norm_eval 2 1; have n22 := norm_eval 2 2
  have n23 := norm_eval 2 3; have n24 := norm_eval 2 4
  have n31 := norm_eval 3 1; have n32 := norm_eval 3 2
  have n33 := norm_eval 3 3; have n34 := norm_eval 3 4
  have n41 := norm_eval 4 1; have n42 := norm_eval 4 2
  have n43 := norm_eval 4 3; have n44 := norm_eval 4 4
  dsimp at n11 n12 n13 n14 n21 n22 n23 n24 n31 n32 n33 n34 n41 n42 n43 n44
  let p := legP α (legP β v)
  have hp4 : p + p + p + p = 0 := by
    have hlin : p + p + p + p =
        ((v + homIter α 1 (homIter β 1 v) + homIter α 2 (homIter β 2 v) +
            homIter α 3 (homIter β 3 v) + homIter α 4 (homIter β 4 v)) -
         (v + homIter α 1 (homIter β 2 v) + homIter α 2 (homIter β 4 v) +
            homIter α 3 (homIter β 1 v) + homIter α 4 (homIter β 3 v)) -
         (v + homIter α 1 (homIter β 3 v) + homIter α 2 (homIter β 1 v) +
            homIter α 3 (homIter β 4 v) + homIter α 4 (homIter β 2 v)) +
         (v + homIter α 1 (homIter β 4 v) + homIter α 2 (homIter β 3 v) +
            homIter α 3 (homIter β 2 v) + homIter α 4 (homIter β 1 v))) -
        ((v + homIter α 2 (homIter β 1 v) + homIter α 4 (homIter β 2 v) +
            homIter α 1 (homIter β 3 v) + homIter α 3 (homIter β 4 v)) -
         (v + homIter α 2 (homIter β 2 v) + homIter α 4 (homIter β 4 v) +
            homIter α 1 (homIter β 1 v) + homIter α 3 (homIter β 3 v)) -
         (v + homIter α 2 (homIter β 3 v) + homIter α 4 (homIter β 1 v) +
            homIter α 1 (homIter β 4 v) + homIter α 3 (homIter β 2 v)) +
         (v + homIter α 2 (homIter β 4 v) + homIter α 4 (homIter β 3 v) +
            homIter α 1 (homIter β 2 v) + homIter α 3 (homIter β 1 v))) -
        ((v + homIter α 3 (homIter β 1 v) + homIter α 1 (homIter β 2 v) +
            homIter α 4 (homIter β 3 v) + homIter α 2 (homIter β 4 v)) -
         (v + homIter α 3 (homIter β 2 v) + homIter α 1 (homIter β 4 v) +
            homIter α 4 (homIter β 1 v) + homIter α 2 (homIter β 3 v)) -
         (v + homIter α 3 (homIter β 3 v) + homIter α 1 (homIter β 1 v) +
            homIter α 4 (homIter β 4 v) + homIter α 2 (homIter β 2 v)) +
         (v + homIter α 3 (homIter β 4 v) + homIter α 1 (homIter β 3 v) +
            homIter α 4 (homIter β 2 v) + homIter α 2 (homIter β 1 v))) +
        ((v + homIter α 4 (homIter β 1 v) + homIter α 3 (homIter β 2 v) +
            homIter α 2 (homIter β 3 v) + homIter α 1 (homIter β 4 v)) -
         (v + homIter α 4 (homIter β 2 v) + homIter α 3 (homIter β 4 v) +
            homIter α 2 (homIter β 1 v) + homIter α 1 (homIter β 3 v)) -
         (v + homIter α 4 (homIter β 3 v) + homIter α 3 (homIter β 1 v) +
            homIter α 2 (homIter β 4 v) + homIter α 1 (homIter β 2 v)) +
         (v + homIter α 4 (homIter β 4 v) + homIter α 3 (homIter β 3 v) +
            homIter α 2 (homIter β 2 v) + homIter α 1 (homIter β 1 v))) := by
      dsimp [p, legP]
      simp only [map_add, map_sub]
      abel
    rw [hlin, n11, n12, n13, n14, n21, n22, n23, n24, n31, n32, n33, n34, n41, n42, n43, n44]
    abel
  have hp0 : legP α (legP β v) = 0 := five_torsion_eq_zero_of_four h5 hp4
  have hsq1_two : addSqDiff α (legP β v) + addSqDiff α (legP β v) = 0 := by
    rw [← legR_legP_eq_two_sqDiff α hα5 (legP β v), hp0]
    dsimp [legR]
    simp [homIter]
  have hsq1 : addSqDiff α (legP β v) = 0 := five_torsion_eq_zero_of_two h5 hsq1_two
  have hcomm_sq : ∀ n x, addSqDiff α (homIter β n x) = homIter β n (addSqDiff α x) := by
    intro n x
    dsimp [addSqDiff]
    simp only [map_add, map_sub]
    rw [← homIter_comm_one β α (fun z ↦ (hcomm z).symm) n x,
      ← homIter_comm_one β α (fun z ↦ (hcomm z).symm) n (α x)]
  have hsq2_two : addSqDiff α (addSqDiff β v) + addSqDiff α (addSqDiff β v) = 0 := by
    rw [← map_add (addSqDiff α), ← legR_legP_eq_two_sqDiff β hβ5 v]
    dsimp [legR]
    simp only [map_add, map_sub, map_neg, hcomm_sq, hsq1, map_zero]
    abel
  exact five_torsion_eq_zero_of_two h5 hsq2_two

private lemma sqDiffSpan_invariant {A W : Type*} [Group A] [AddCommGroup W]
    (ρ : A → (W →+ W))
    (hρ_mul : ∀ a b w, ρ (a * b) w = ρ a (ρ b w))
    (b : A) {w : W} (hw : w ∈ sqDiffSpan ρ) :
    ρ b w ∈ sqDiffSpan ρ := by
  refine AddSubgroup.closure_induction
    (fun _ hu ↦ ?_)
    (by rw [map_zero]; exact (sqDiffSpan ρ).zero_mem)
    (fun x y _ _ ihx ihy ↦ by rw [map_add]; exact (sqDiffSpan ρ).add_mem ihx ihy)
    (fun x _ ihx ↦ by rw [map_neg]; exact (sqDiffSpan ρ).neg_mem ihx)
    hw
  obtain ⟨a, x, rfl⟩ := hu
  apply AddSubgroup.subset_closure
  refine ⟨b * a * b⁻¹, ρ b x, ?_⟩
  have h1 : ∀ z, ρ (b * a * b⁻¹) (ρ b z) = ρ b (ρ a z) := by
    intro z
    rw [← hρ_mul, mul_assoc, inv_mul_cancel, mul_one, hρ_mul]
  rw [h1 x, h1 (ρ a x)]
  simp only [map_add, map_sub]

/-- **Triple-Difference Containment in Square-Difference Span** (`ConjugationTests.md` §2,
`ThreeShifts.md` §3): For any group `A` acting by additive endomorphisms `ρ : A → (W →+ W)` on a
`5`-torsion abelian group `W`, every triple difference `(ρ a - 1)((ρ b - 1)((ρ c - 1) w))` lies
in `sqDiffSpan ρ`. -/
theorem exponent_five_triple_diff_mem_sq_diff_span {A W : Type*} [Group A] [AddCommGroup W]
    (h5 : ∀ w : W, (5 : ℕ) • w = 0) (ρ : A → (W →+ W))
    (hρ_one : ∀ w, ρ 1 w = w)
    (hρ_mul : ∀ g₁ g₂ w, ρ (g₁ * g₂) w = ρ g₁ (ρ g₂ w))
    (a b c : A) (w : W) :
    addDiff (ρ a) (addDiff (ρ b) (addDiff (ρ c) w)) ∈ sqDiffSpan ρ := by
  let S := sqDiffSpan ρ
  let Q := W ⧸ S
  have h5Q : ∀ q : Q, (5 : ℕ) • q = 0 := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [← QuotientAddGroup.mk_nsmul, h5 x, QuotientAddGroup.mk_zero]
  let ρQ : A → (Q →+ Q) := fun g ↦
    QuotientAddGroup.map S S (ρ g) (fun _ hx ↦ sqDiffSpan_invariant ρ hρ_mul g hx)
  have hρQ_mul : ∀ (g₁ g₂ : A) (q : Q), ρQ (g₁ * g₂) q = ρQ g₁ (ρQ g₂ q) := by
    intro g₁ g₂ q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    change QuotientAddGroup.mk (ρ (g₁ * g₂) x) = QuotientAddGroup.mk (ρ g₁ (ρ g₂ x))
    rw [hρ_mul]
  have hρQ_inv_left : ∀ (g : A) (q : Q), ρQ g (ρQ g⁻¹ q) = q := by
    intro g q
    rw [← hρQ_mul, mul_inv_cancel]
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    change QuotientAddGroup.mk (ρ 1 x) = QuotientAddGroup.mk x
    rw [hρ_one]
  have hsqQ : ∀ (g : A) (q : Q), ρQ g (ρQ g q) - (ρQ g q + ρQ g q) + q = 0 := by
    intro g q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    change QuotientAddGroup.mk (ρ g (ρ g x) - (ρ g x + ρ g x) + x) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    exact AddSubgroup.subset_closure ⟨g, x, rfl⟩
  let δ : A → (Q →+ Q) := fun g ↦ addDiff (ρQ g)
  have hδ_inv : ∀ (g : A) (q : Q), δ g⁻¹ q = -δ g q := by
    intro g q
    have h0 := hsqQ g (ρQ g⁻¹ q)
    rw [hρQ_inv_left g q] at h0
    dsimp [δ, addDiff]
    calc ρQ g⁻¹ q - q
        = (ρQ g q - (q + q) + ρQ g⁻¹ q) - (ρQ g q - q) := by abel
      _ = 0 - (ρQ g q - q) := by rw [h0]
      _ = -(ρQ g q - q) := by abel
  have hδ_mul : ∀ (g₁ g₂ : A) (q : Q),
      δ (g₁ * g₂) q = δ g₁ (δ g₂ q) + δ g₁ q + δ g₂ q := by
    intro g₁ g₂ q
    dsimp [δ, addDiff]
    rw [hρQ_mul, map_sub]
    abel
  have hanti : ∀ (g₁ g₂ : A) (q : Q), δ g₁ (δ g₂ q) = -δ g₂ (δ g₁ q) := by
    intro g₁ g₂ q
    have ha := hδ_inv (g₁ * g₂) q
    rw [mul_inv_rev, hδ_mul g₂⁻¹ g₁⁻¹ q, hδ_mul g₁ g₂ q] at ha
    have hb : δ g₂⁻¹ (δ g₁⁻¹ q) = δ g₂ (δ g₁ q) := by
      rw [hδ_inv g₁ q, map_neg, hδ_inv g₂ (δ g₁ q), neg_neg]
    rw [hb, hδ_inv g₂ q, hδ_inv g₁ q] at ha
    calc δ g₁ (δ g₂ q)
        = (δ g₂ (δ g₁ q) + -δ g₂ q + -δ g₁ q) -
            -(δ g₁ (δ g₂ q) + δ g₁ q + δ g₂ q) - δ g₂ (δ g₁ q) := by abel
      _ = -(δ g₁ (δ g₂ q) + δ g₁ q + δ g₂ q) -
            -(δ g₁ (δ g₂ q) + δ g₁ q + δ g₂ q) - δ g₂ (δ g₁ q) := by rw [ha]
      _ = -δ g₂ (δ g₁ q) := by abel
  let q₀ : Q := QuotientAddGroup.mk w
  have hpath1 : δ a (δ b (δ c q₀)) = δ c (δ a (δ b q₀)) := by
    symm
    rw [hanti c a (δ b q₀), hanti c b q₀, map_neg, neg_neg]
  have hpath2 : δ c (δ a (δ b q₀)) = -δ a (δ b (δ c q₀)) := by
    have hexp : δ a (δ b q₀) = δ (a * b) q₀ - δ a q₀ - δ b q₀ := by
      rw [hδ_mul a b q₀]; abel
    have hexp2 : δ a (δ b (δ c q₀)) = δ (a * b) (δ c q₀) - δ a (δ c q₀) - δ b (δ c q₀) := by
      rw [hδ_mul a b (δ c q₀)]; abel
    rw [hexp, map_sub, map_sub, hanti c (a * b) q₀, hanti c a q₀, hanti c b q₀, hexp2]
    abel
  have htwo : δ a (δ b (δ c q₀)) + δ a (δ b (δ c q₀)) = 0 := by
    calc δ a (δ b (δ c q₀)) + δ a (δ b (δ c q₀))
        = δ c (δ a (δ b q₀)) + δ a (δ b (δ c q₀)) := by rw [← hpath1]
      _ = -δ a (δ b (δ c q₀)) + δ a (δ b (δ c q₀)) := by rw [hpath2]
      _ = 0 := by abel
  have hzero : δ a (δ b (δ c q₀)) = 0 := five_torsion_eq_zero_of_two h5Q htwo
  change QuotientAddGroup.mk (addDiff (ρ a) (addDiff (ρ b) (addDiff (ρ c) w))) = 0 at hzero
  exact (QuotientAddGroup.eq_zero_iff _).mp hzero

/-- **Square-Difference Span Equals Difference Span** (`ConjugationTests.md` §2): If `W` is
`5`-torsion and spanned by single differences `ρ a w - w` (`a : A`, `w : W`), then `W` is spanned
by square-differences `ρ a (ρ a w) - 2 (ρ a w) + w`. -/
theorem exponent_five_diff_span_eq_sq_diff_span {A W : Type*} [Group A] [AddCommGroup W]
    (h5 : ∀ w : W, (5 : ℕ) • w = 0) (ρ : A → (W →+ W))
    (hρ_one : ∀ w, ρ 1 w = w)
    (hρ_mul : ∀ g₁ g₂ w, ρ (g₁ * g₂) w = ρ g₁ (ρ g₂ w))
    (hspan : AddSubgroup.closure {u : W | ∃ (a : A) (w : W), u = ρ a w - w} = ⊤) :
    sqDiffSpan ρ = ⊤ := by
  let D1 : AddSubgroup W → AddSubgroup W := fun M ↦
    AddSubgroup.closure {u : W | ∃ (a : A) (m : W), m ∈ M ∧ u = ρ a m - m}
  have htop_D1 : ∀ M : AddSubgroup W, M = ⊤ → D1 M = ⊤ := by
    intro M hM
    rw [hM]
    apply top_unique
    conv_lhs => rw [← hspan]
    apply AddSubgroup.closure_mono
    rintro u ⟨a, w, rfl⟩
    exact ⟨a, w, trivial, rfl⟩
  have h1 : D1 ⊤ = ⊤ := htop_D1 ⊤ rfl
  have h2 : D1 (D1 ⊤) = ⊤ := htop_D1 (D1 ⊤) h1
  have h3 : D1 (D1 (D1 ⊤)) = ⊤ := htop_D1 (D1 (D1 ⊤)) h2
  apply top_unique
  rw [← h3]
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨a, m2, hm2, rfl⟩
  change addDiff (ρ a) m2 ∈ sqDiffSpan ρ
  refine AddSubgroup.closure_induction
    (fun _ ⟨b, m1, hm1, heq1⟩ ↦ by
      subst heq1
      change addDiff (ρ a) (addDiff (ρ b) m1) ∈ sqDiffSpan ρ
      refine AddSubgroup.closure_induction
        (fun _ ⟨c, m0, _, heq0⟩ ↦ by
          subst heq0
          exact exponent_five_triple_diff_mem_sq_diff_span h5 ρ hρ_one hρ_mul a b c m0)
        (by rw [map_zero, map_zero]; exact (sqDiffSpan ρ).zero_mem)
        (fun x y _ _ ihx ihy ↦ by
          rw [map_add, map_add]; exact (sqDiffSpan ρ).add_mem ihx ihy)
        (fun x _ ihx ↦ by rw [map_neg, map_neg]; exact (sqDiffSpan ρ).neg_mem ihx)
        hm1)
    (by rw [map_zero]; exact (sqDiffSpan ρ).zero_mem)
    (fun x y _ _ ihx ihy ↦ by rw [map_add]; exact (sqDiffSpan ρ).add_mem ihx ihy)
    (fun x _ ihx ↦ by rw [map_neg]; exact (sqDiffSpan ρ).neg_mem ihx)
    hm2

end TwoOperatorCalculus

section SecondDerivedAndPerfectCommutator

private lemma conj_comm_mem_comm {G : Type*} [Group G] {A B : Subgroup G}
    (hAnormB : ∀ a ∈ A, ∀ b ∈ B, a * b * a⁻¹ ∈ B)
    (a : G) (ha : a ∈ A) {z : G} (hz : z ∈ ⁅A, B⁆) :
    a * z * a⁻¹ ∈ ⁅A, B⁆ := by
  rw [Subgroup.commutator_def] at hz ⊢
  refine Subgroup.closure_induction
    (fun _ ⟨p, hp, q, hq, heq⟩ ↦ by
      subst heq
      have h1 : a * ⁅p, q⁆ * a⁻¹ = ⁅a * p * a⁻¹, a * q * a⁻¹⁆ := by
        simp only [commutatorElement_def]; group
      rw [h1]
      exact Subgroup.subset_closure
        ⟨a * p * a⁻¹, A.mul_mem (A.mul_mem ha hp) (A.inv_mem ha),
          a * q * a⁻¹, hAnormB a ha q hq, rfl⟩)
    (by simp)
    (fun x y _ _ ihx ihy ↦ by
      rw [show a * (x * y) * a⁻¹ = (a * x * a⁻¹) * (a * y * a⁻¹) by group]
      exact Subgroup.mul_mem _ ihx ihy)
    (fun x _ ihx ↦ by
      rw [show a * x⁻¹ * a⁻¹ = (a * x * a⁻¹)⁻¹ by group]
      exact Subgroup.inv_mem _ ihx)
    hz

private lemma comm_normal_in_left {G : Type*} [Group G] (A B : Subgroup G)
    (a : G) (ha : a ∈ A) {z : G} (hz : z ∈ ⁅A, B⁆) :
    a * z * a⁻¹ ∈ ⁅A, B⁆ := by
  rw [Subgroup.commutator_def] at hz ⊢
  refine Subgroup.closure_induction
    (fun _ ⟨p, hp, q, hq, heq⟩ ↦ by
      subst heq
      have h1 : a * ⁅p, q⁆ * a⁻¹ = ⁅a * p, q⁆ * ⁅a, q⁆⁻¹ := by
        simp only [commutatorElement_def]; group
      rw [h1]
      exact Subgroup.mul_mem _
        (Subgroup.subset_closure ⟨a * p, A.mul_mem ha hp, q, hq, rfl⟩)
        (Subgroup.inv_mem _ (Subgroup.subset_closure ⟨a, ha, q, hq, rfl⟩)))
    (by simp)
    (fun x y _ _ ihx ihy ↦ by
      rw [show a * (x * y) * a⁻¹ = (a * x * a⁻¹) * (a * y * a⁻¹) by group]
      exact Subgroup.mul_mem _ ihx ihy)
    (fun x _ ihx ↦ by
      rw [show a * x⁻¹ * a⁻¹ = (a * x * a⁻¹)⁻¹ by group]
      exact Subgroup.inv_mem _ ihx)
    hz

private lemma comm_normal_in_right {G : Type*} [Group G] (A B : Subgroup G)
    (b : G) (hb : b ∈ B) {z : G} (hz : z ∈ ⁅A, B⁆) :
    b * z * b⁻¹ ∈ ⁅A, B⁆ := by
  rw [Subgroup.commutator_comm] at hz ⊢
  exact comm_normal_in_left B A b hb hz

private lemma comm_conj_on_abelian {G : Type*} [Group G] {U V L : Subgroup G}
    (hLab : ∀ x ∈ L, ∀ y ∈ L, x * y = y * x)
    (hUnorm : ∀ u ∈ U, ∀ x ∈ L, u * x * u⁻¹ ∈ L)
    (hVnorm : ∀ v ∈ V, ∀ x ∈ L, v * x * v⁻¹ ∈ L)
    (hUV : ⁅U, V⁆ ≤ L)
    {u : G} (hu : u ∈ U) {v : G} (hv : v ∈ V) {x : G} (hx : x ∈ L) :
    u * (v * x * v⁻¹) * u⁻¹ = v * (u * x * u⁻¹) * v⁻¹ := by
  let y := v * (u * x * u⁻¹) * v⁻¹
  have hy : y ∈ L := hVnorm v hv _ (hUnorm u hu x hx)
  have hc : ⁅u, v⁆ ∈ L := hUV (Subgroup.commutator_mem_commutator hu hv)
  have hcomm_cy : ⁅u, v⁆ * y = y * ⁅u, v⁆ := hLab _ hc _ hy
  calc u * (v * x * v⁻¹) * u⁻¹
      = (⁅u, v⁆ * y) * ⁅u, v⁆⁻¹ := by dsimp [y]; simp only [commutatorElement_def]; group
    _ = (y * ⁅u, v⁆) * ⁅u, v⁆⁻¹ := by rw [hcomm_cy]
    _ = y := by group

private lemma comm_other_norm {G : Type*} [Group G] {U V L K : Subgroup G}
    (hLab : ∀ x ∈ L, ∀ y ∈ L, x * y = y * x)
    (hUnormL : ∀ u ∈ U, ∀ x ∈ L, u * x * u⁻¹ ∈ L)
    (hVnormL : ∀ v ∈ V, ∀ x ∈ L, v * x * v⁻¹ ∈ L)
    (hUV : ⁅U, V⁆ ≤ L) (hKL : K ≤ L)
    (hVnormK : ∀ v ∈ V, ∀ k ∈ K, v * k * v⁻¹ ∈ K)
    {v : G} (hv : v ∈ V) {z : G} (hz : z ∈ ⁅U, K⁆) :
    v * z * v⁻¹ ∈ ⁅U, K⁆ := by
  rw [Subgroup.commutator_def] at hz ⊢
  refine Subgroup.closure_induction
    (fun _ ⟨u, hu, k, hk, heq⟩ ↦ by
      subst heq
      have h1 : v * ⁅u, k⁆ * v⁻¹ = (v * (u * k * u⁻¹) * v⁻¹) * (v * k * v⁻¹)⁻¹ := by
        simp only [commutatorElement_def]; group
      rw [h1, ← comm_conj_on_abelian hLab hUnormL hVnormL hUV hu hv (hKL hk)]
      have h2 : (u * (v * k * v⁻¹) * u⁻¹) * (v * k * v⁻¹)⁻¹ = ⁅u, v * k * v⁻¹⁆ :=
        (commutatorElement_def u (v * k * v⁻¹)).symm
      rw [h2]
      exact Subgroup.subset_closure ⟨u, hu, v * k * v⁻¹, hVnormK v hv k hk, rfl⟩)
    (by simp)
    (fun x y _ _ ihx ihy ↦ by
      rw [show v * (x * y) * v⁻¹ = (v * x * v⁻¹) * (v * y * v⁻¹) by group]
      exact Subgroup.mul_mem _ ihx ihy)
    (fun x _ ihx ↦ by
      rw [show v * x⁻¹ * v⁻¹ = (v * x * v⁻¹)⁻¹ by group]
      exact Subgroup.inv_mem _ ihx)
    hz

private lemma derived_comm_le_step {G : Type*} [Group G] {A B L K : Subgroup G}
    (hLab : ∀ x ∈ L, ∀ y ∈ L, x * y = y * x)
    (hKL : K ≤ L)
    (hAnormK : ∀ a ∈ A, ∀ k ∈ K, a * k * a⁻¹ ∈ K)
    (hAB : ⁅A, B⁆ ≤ K) :
    ⁅⁅A, A⁆, B⁆ ≤ ⁅A, K⁆ := by
  have hAnormAK : ∀ a ∈ A, ∀ z ∈ ⁅A, K⁆, a * z * a⁻¹ ∈ ⁅A, K⁆ :=
    fun a ha _ hz ↦ conj_comm_mem_comm hAnormK a ha hz
  rw [Subgroup.commutator_def, Subgroup.closure_le]
  rintro _ ⟨g, hg, b, hb, rfl⟩
  suffices hpair : g ∈ A ∧ ⁅g, b⁆ ∈ ⁅A, K⁆ from hpair.2
  rw [Subgroup.commutator_def] at hg
  refine Subgroup.closure_induction
    (fun _ ⟨a₁, ha₁, a₂, ha₂, heq⟩ ↦ by
      subst heq
      have hcommA : ⁅a₁, a₂⁆ ∈ A := by
        rw [commutatorElement_def]
        exact A.mul_mem (A.mul_mem (A.mul_mem ha₁ ha₂) (A.inv_mem ha₁)) (A.inv_mem ha₂)
      refine ⟨hcommA, ?_⟩
      let x := a₁ * a₂
      let y := a₂ * a₁
      have hxA : x ∈ A := A.mul_mem ha₁ ha₂
      have hyA : y ∈ A := A.mul_mem ha₂ ha₁
      have hb1 : ⁅a₁, b⁆ ∈ K := hAB (Subgroup.commutator_mem_commutator ha₁ hb)
      have hb2 : ⁅a₂, b⁆ ∈ K := hAB (Subgroup.commutator_mem_commutator ha₂ hb)
      let p := ⁅x, b⁆
      let q := ⁅y, b⁆
      have hpK : p ∈ K := hAB (Subgroup.commutator_mem_commutator hxA hb)
      have hqK : q ∈ K := hAB (Subgroup.commutator_mem_commutator hyA hb)
      have hp_eq : p = ⁅a₁, ⁅a₂, b⁆⁆ * (⁅a₂, b⁆ * ⁅a₁, b⁆) := by
        dsimp [p, x]; simp only [commutatorElement_def]; group
      have hq_eq : q = ⁅a₂, ⁅a₁, b⁆⁆ * (⁅a₁, b⁆ * ⁅a₂, b⁆) := by
        dsimp [q, y]; simp only [commutatorElement_def]; group
      have hcomm12 : ⁅a₂, b⁆ * ⁅a₁, b⁆ = ⁅a₁, b⁆ * ⁅a₂, b⁆ := hLab _ (hKL hb2) _ (hKL hb1)
      have hpq : q⁻¹ * p ∈ ⁅A, K⁆ := by
        rw [hLab _ (hKL (K.inv_mem hqK)) _ (hKL hpK)]
        have hdiff : p * q⁻¹ = ⁅a₁, ⁅a₂, b⁆⁆ * ⁅a₂, ⁅a₁, b⁆⁆⁻¹ := by
          rw [hp_eq, hcomm12, hq_eq]; group
        rw [hdiff]
        exact (⁅A, K⁆).mul_mem (Subgroup.commutator_mem_commutator ha₁ hb2)
          ((⁅A, K⁆).inv_mem (Subgroup.commutator_mem_commutator ha₂ hb1))
      have hxy : ⁅a₁, a₂⁆ = x * y⁻¹ := by dsimp [x, y]; simp only [commutatorElement_def]; group
      have hexp : ⁅x * y⁻¹, b⁆ =
          (x * ⁅y⁻¹, q⁻¹⁆ * x⁻¹) * ⁅x, q⁻¹⁆ * (q⁻¹ * p) := by
        dsimp [p, q]; simp only [commutatorElement_def]; group
      rw [hxy, hexp]
      have ht1 : x * ⁅y⁻¹, q⁻¹⁆ * x⁻¹ ∈ ⁅A, K⁆ :=
        hAnormAK x hxA _ (Subgroup.commutator_mem_commutator (A.inv_mem hyA) (K.inv_mem hqK))
      have ht2 : ⁅x, q⁻¹⁆ ∈ ⁅A, K⁆ :=
        Subgroup.commutator_mem_commutator hxA (K.inv_mem hqK)
      exact (⁅A, K⁆).mul_mem ((⁅A, K⁆).mul_mem ht1 ht2) hpq)
    ⟨A.one_mem, by simp [commutatorElement_def]⟩
    (fun x y _ _ ihx ihy ↦ by
      refine ⟨A.mul_mem ihx.1 ihy.1, ?_⟩
      have hmul : ⁅x * y, b⁆ = (x * ⁅y, b⁆ * x⁻¹) * ⁅x, b⁆ := by
        simp only [commutatorElement_def]; group
      rw [hmul]
      exact (⁅A, K⁆).mul_mem (hAnormAK x ihx.1 _ ihy.2) ihx.2)
    (fun x _ ihx ↦ by
      refine ⟨A.inv_mem ihx.1, ?_⟩
      have hinv : ⁅x⁻¹, b⁆ = x⁻¹ * ⁅x, b⁆⁻¹ * (x⁻¹)⁻¹ := by
        simp only [commutatorElement_def]; group
      rw [hinv]
      exact hAnormAK x⁻¹ (A.inv_mem ihx.1) _ ((⁅A, K⁆).inv_mem ihx.2))
    hg

private lemma derived_act_le_double {G : Type*} [Group G] {A L K : Subgroup G}
    (hLab : ∀ x ∈ L, ∀ y ∈ L, x * y = y * x)
    (hKL : K ≤ L)
    (hAnormK : ∀ a ∈ A, ∀ k ∈ K, a * k * a⁻¹ ∈ K) :
    ⁅⁅A, A⁆, K⁆ ≤ ⁅A, ⁅A, K⁆⁆ := by
  have hAK_le_L : ⁅A, K⁆ ≤ L := by
    refine (?_ : ⁅A, K⁆ ≤ K).trans hKL
    rw [Subgroup.commutator_def, Subgroup.closure_le]
    rintro _ ⟨a, ha, k, hk, rfl⟩
    rw [commutatorElement_def]
    exact K.mul_mem (hAnormK a ha k hk) (K.inv_mem hk)
  exact derived_comm_le_step hLab hAK_le_L
    (fun a ha _ hz ↦ conj_comm_mem_comm hAnormK a ha hz) le_rfl

/-- **Second-Derived Commutation on an Abelian Normal Target (`[U'', V''] = 1`)**
(`ThreeShifts.md` §3 eq. (3)): In any group `G` of exponent dividing `5`, if subgroups `U, V ≤ G`
normalize an abelian subgroup `L ≤ G` and `⁅U, V⁆ ≤ L`, then
`⁅⁅⁅U, U⁆, ⁅U, U⁆⁆, ⁅⁅V, V⁆, ⁅V, V⁆⁆⁆ = ⊥`. -/
theorem exponent_five_second_derived_comm_on_abelian_trivial {G : Type*} [Group G]
    (h5 : IsExponentFive G) (U V L : Subgroup G)
    (hLab : ∀ x ∈ L, ∀ y ∈ L, x * y = y * x)
    (hUnorm : ∀ u ∈ U, ∀ x ∈ L, u * x * u⁻¹ ∈ L)
    (hVnorm : ∀ v ∈ V, ∀ x ∈ L, v * x * v⁻¹ ∈ L)
    (hUV : ⁅U, V⁆ ≤ L) :
    ⁅⁅⁅U, U⁆, ⁅U, U⁆⁆, ⁅⁅V, V⁆, ⁅V, V⁆⁆⁆ = ⊥ := by
  let U' := ⁅U, U⁆
  let V' := ⁅V, V⁆
  have hU'le : U' ≤ U := by
    dsimp only [U']
    rw [Subgroup.commutator_def, Subgroup.closure_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [commutatorElement_def]
    exact U.mul_mem (U.mul_mem (U.mul_mem ha hb) (U.inv_mem ha)) (U.inv_mem hb)
  have hV'le : V' ≤ V := by
    dsimp only [V']
    rw [Subgroup.commutator_def, Subgroup.closure_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [commutatorElement_def]
    exact V.mul_mem (V.mul_mem (V.mul_mem ha hb) (V.inv_mem ha)) (V.inv_mem hb)
  have hsubL : ∀ (A S : Subgroup G), S ≤ L → (∀ a ∈ A, ∀ s ∈ S, a * s * a⁻¹ ∈ S) → ⁅A, S⁆ ≤ S := by
    intro A S _ hAnormS
    rw [Subgroup.commutator_def, Subgroup.closure_le]
    rintro _ ⟨a, ha, s, hs, rfl⟩
    rw [commutatorElement_def]
    exact S.mul_mem (hAnormS a ha s hs) (S.inv_mem hs)
  let L₁ := ⁅U, L⁆
  have hL₁_le : L₁ ≤ L := hsubL U L le_rfl hUnorm
  have hUnormL₁ : ∀ u ∈ U, ∀ x ∈ L₁, u * x * u⁻¹ ∈ L₁ :=
    fun u hu _ hx ↦ conj_comm_mem_comm hUnorm u hu hx
  have hVnormL₁ : ∀ v ∈ V, ∀ x ∈ L₁, v * x * v⁻¹ ∈ L₁ :=
    fun v hv _ hx ↦ comm_other_norm hLab hUnorm hVnorm hUV le_rfl hVnorm hv hx
  let L₂ := ⁅U, L₁⁆
  have hL₂_le : L₂ ≤ L := (hsubL U L₁ hL₁_le hUnormL₁).trans hL₁_le
  have hUnormL₂ : ∀ u ∈ U, ∀ x ∈ L₂, u * x * u⁻¹ ∈ L₂ :=
    fun u hu _ hx ↦ conj_comm_mem_comm hUnormL₁ u hu hx
  have hVnormL₂ : ∀ v ∈ V, ∀ x ∈ L₂, v * x * v⁻¹ ∈ L₂ :=
    fun v hv _ hx ↦ comm_other_norm hLab hUnorm hVnorm hUV hL₁_le hVnormL₁ hv hx
  let L₃ := ⁅U, L₂⁆
  have hL₃_le : L₃ ≤ L := (hsubL U L₂ hL₂_le hUnormL₂).trans hL₂_le
  have hVnormL₃ : ∀ v ∈ V, ∀ x ∈ L₃, v * x * v⁻¹ ∈ L₃ :=
    fun v hv _ hx ↦ comm_other_norm hLab hUnorm hVnorm hUV hL₂_le hVnormL₂ hv hx
  have hU'V : ⁅U', V⁆ ≤ L₁ := derived_comm_le_step hLab le_rfl hUnorm hUV
  have hVU' : ⁅V, U'⁆ ≤ L₁ := Subgroup.commutator_comm U' V ▸ hU'V
  let K₁ := ⁅V, L₁⁆
  have hK₁_le : K₁ ≤ L := (hsubL V L₁ hL₁_le hVnormL₁).trans hL₁_le
  have hUnormK₁ : ∀ u ∈ U, ∀ x ∈ K₁, u * x * u⁻¹ ∈ K₁ :=
    fun u hu _ hx ↦
      comm_other_norm hLab hVnorm hUnorm (Subgroup.commutator_comm U V ▸ hUV) hL₁_le hUnormL₁ hu hx
  have hV'U' : ⁅V', U'⁆ ≤ K₁ := derived_comm_le_step hLab hL₁_le hVnormL₁ hVU'
  have hU'V' : ⁅U', V'⁆ ≤ K₁ := Subgroup.commutator_comm V' U' ▸ hV'U'
  have hU''V' : ⁅⁅U', U'⁆, V'⁆ ≤ ⁅U', K₁⁆ :=
    derived_comm_le_step hLab hK₁_le (fun u hu ↦ hUnormK₁ u (hU'le hu)) hU'V'
  have hU'K₁ : ⁅U', K₁⁆ ≤ ⁅U, ⁅U, K₁⁆⁆ := derived_act_le_double hLab hK₁_le hUnormK₁
  have hcomm_VL : ∀ (S : Subgroup G), S ≤ L →
      (∀ u ∈ U, ∀ s ∈ S, u * s * u⁻¹ ∈ S) →
      (∀ v ∈ V, ∀ s ∈ S, v * s * v⁻¹ ∈ S) →
      ⁅U, ⁅V, S⁆⁆ ≤ ⁅V, ⁅U, S⁆⁆ := by
    intro S hSL hUnS hVnS
    rw [Subgroup.commutator_def, Subgroup.closure_le]
    rintro _ ⟨u, hu, z, hz, rfl⟩
    suffices hpair : z ∈ ⁅V, S⁆ ∧ ⁅u, z⁆ ∈ ⁅V, ⁅U, S⁆⁆ from hpair.2
    rw [Subgroup.commutator_def] at hz
    refine Subgroup.closure_induction
      (fun _ ⟨v, hv, s, hs, heq⟩ ↦ by
        subst heq
        refine ⟨Subgroup.commutator_mem_commutator hv hs, ?_⟩
        have hvsL : v * s * v⁻¹ ∈ L := hSL (hVnS v hv s hs)
        have husL : u * s * u⁻¹ ∈ L := hSL (hUnS u hu s hs)
        have hsL : s ∈ L := hSL hs
        have hvus : u * (v * s * v⁻¹) * u⁻¹ = v * (u * s * u⁻¹) * v⁻¹ :=
          comm_conj_on_abelian hLab hUnorm hVnorm hUV hu hv hsL
        have hid : ⁅u, ⁅v, s⁆⁆ = ⁅v, ⁅u, s⁆⁆ := by
          calc ⁅u, ⁅v, s⁆⁆
              = (u * ((v * s * v⁻¹) * s⁻¹) * u⁻¹) * (s * (v * s * v⁻¹)⁻¹) := by
                simp only [commutatorElement_def]; group
            _ = (u * (v * s * v⁻¹) * u⁻¹) * ((u * s * u⁻¹)⁻¹ * s) * (v * s * v⁻¹)⁻¹ := by group
            _ = (u * (v * s * v⁻¹) * u⁻¹) * (s * (u * s * u⁻¹)⁻¹) * (v * s * v⁻¹)⁻¹ := by
                rw [hLab _ (L.inv_mem husL) _ hsL]
            _ = (u * (v * s * v⁻¹) * u⁻¹) * ((v * s * v⁻¹)⁻¹ * s) * (u * s * u⁻¹)⁻¹ := by
                have hc1 : (s * (u * s * u⁻¹)⁻¹) * (v * s * v⁻¹)⁻¹ =
                    (v * s * v⁻¹)⁻¹ * (s * (u * s * u⁻¹)⁻¹) :=
                  hLab _ (L.mul_mem hsL (L.inv_mem husL)) _ (L.inv_mem hvsL)
                rw [mul_assoc (u * (v * s * v⁻¹) * u⁻¹), hc1]; group
            _ = (v * (u * s * u⁻¹) * v⁻¹) * (v * s⁻¹ * v⁻¹) * (s * (u * s * u⁻¹)⁻¹) := by
                rw [hvus]; group
            _ = ⁅v, ⁅u, s⁆⁆ := by simp only [commutatorElement_def]; group
        rw [hid]
        exact Subgroup.commutator_mem_commutator hv (Subgroup.commutator_mem_commutator hu hs))
      ⟨(⁅V, S⁆).one_mem, by simp [commutatorElement_def]⟩
      (fun x y _ _ ihx ihy ↦ by
        refine ⟨(⁅V, S⁆).mul_mem ihx.1 ihy.1, ?_⟩
        have h1 : ⁅u, x * y⁆ = ⁅u, x⁆ * (x * ⁅u, y⁆ * x⁻¹) := by
          simp only [commutatorElement_def]; group
        have hxL : x ∈ L := (hsubL V S hSL hVnS).trans hSL ihx.1
        have huyL : ⁅u, y⁆ ∈ L :=
          ((hsubL V ⁅U, S⁆ ((hsubL U S hSL hUnS).trans hSL)
            (fun v hv _ ht ↦ comm_other_norm hLab hUnorm hVnorm hUV hSL hVnS hv ht)).trans
            ((hsubL U S hSL hUnS).trans hSL)) ihy.2
        have hx_fix : x * ⁅u, y⁆ * x⁻¹ = ⁅u, y⁆ := by
          rw [hLab _ hxL _ huyL]; group
        rw [h1, hx_fix]
        exact (⁅V, ⁅U, S⁆⁆).mul_mem ihx.2 ihy.2)
      (fun x _ ihx ↦ by
        refine ⟨(⁅V, S⁆).inv_mem ihx.1, ?_⟩
        have hxL : x ∈ L := (hsubL V S hSL hVnS).trans hSL ihx.1
        have huxL : ⁅u, x⁆ ∈ L :=
          ((hsubL V ⁅U, S⁆ ((hsubL U S hSL hUnS).trans hSL)
            (fun v hv _ ht ↦ comm_other_norm hLab hUnorm hVnorm hUV hSL hVnS hv ht)).trans
            ((hsubL U S hSL hUnS).trans hSL)) ihx.2
        have h1 : ⁅u, x⁻¹⁆ = x⁻¹ * ⁅u, x⁆⁻¹ * x := by
          simp only [commutatorElement_def]; group
        have hx_fix : x⁻¹ * ⁅u, x⁆⁻¹ * x = ⁅u, x⁆⁻¹ := by
          rw [hLab _ (L.inv_mem hxL) _ (L.inv_mem huxL)]; group
        rw [h1, hx_fix]
        exact (⁅V, ⁅U, S⁆⁆).inv_mem ihx.2)
      hz
  have hUK₁ : ⁅U, K₁⁆ ≤ ⁅V, L₂⁆ := hcomm_VL L₁ hL₁_le hUnormL₁ hVnormL₁
  have hUUK₁ : ⁅U, ⁅U, K₁⁆⁆ ≤ ⁅V, L₃⁆ :=
    (Subgroup.commutator_mono le_rfl hUK₁).trans (hcomm_VL L₂ hL₂_le hUnormL₂ hVnormL₂)
  let K₂ := ⁅V, L₃⁆
  have hK₂_le : K₂ ≤ L := (hsubL V L₃ hL₃_le hVnormL₃).trans hL₃_le
  have hVnormK₂ : ∀ v ∈ V, ∀ x ∈ K₂, v * x * v⁻¹ ∈ K₂ :=
    fun v hv _ hx ↦ conj_comm_mem_comm hVnormL₃ v hv hx
  have hVU'' : ⁅V', ⁅U', U'⁆⁆ ≤ K₂ :=
    Subgroup.commutator_comm ⁅U', U'⁆ V' ▸ (hU''V'.trans (hU'K₁.trans hUUK₁))
  have hV''U'' : ⁅⁅V', V'⁆, ⁅U', U'⁆⁆ ≤ ⁅V, ⁅V, K₂⁆⁆ :=
    (derived_comm_le_step hLab hK₂_le (fun v hv ↦ hVnormK₂ v (hV'le hv)) hVU'').trans
      (derived_act_le_double hLab hK₂_le hVnormK₂)
  suffices hbot : ⁅V, ⁅V, K₂⁆⁆ ≤ ⊥ by
    rw [Subgroup.commutator_comm]
    exact le_bot_iff.mp (hV''U''.trans hbot)
  have hL_comm : IsMulCommutative ↥L :=
    isMulCommutative_iff.mpr fun a b ↦ Subtype.ext (hLab a.1 a.2 b.1 b.2)
  let _ : CommGroup ↥L :=
    Group.commGroupOfCenterEqTop (Subgroup.center_eq_top_iff.mpr hL_comm)
  let W := Additive ↥L
  have h5W : ∀ w : W, (5 : ℕ) • w = 0 := by
    intro w
    change Additive.ofMul (Additive.toMul w ^ 5) = Additive.ofMul 1
    congr 1
    exact Subtype.ext (h5 (Additive.toMul w).1)
  let mkHom : ∀ (g : G) (hg : ∀ x ∈ L, g * x * g⁻¹ ∈ L), W →+ W := fun g hg ↦
    { toFun := fun w ↦ Additive.ofMul ⟨g * (Additive.toMul w).1 * g⁻¹,
        hg _ (Additive.toMul w).2⟩
      map_zero' := by
        apply Additive.toMul.injective; apply Subtype.ext
        change g * 1 * g⁻¹ = 1; group
      map_add' := fun w₁ w₂ ↦ by
        apply Additive.toMul.injective; apply Subtype.ext
        change g * ((Additive.toMul w₁).1 * (Additive.toMul w₂).1) * g⁻¹ =
          (g * (Additive.toMul w₁).1 * g⁻¹) * (g * (Additive.toMul w₂).1 * g⁻¹)
        group }
  let ρU : ↥U → (W →+ W) := fun u ↦ mkHom u.1 (hUnorm u.1 u.2)
  let ρV : ↥V → (W →+ W) := fun v ↦ mkHom v.1 (hVnorm v.1 v.2)
  have hρU_one : ∀ w : W, ρU 1 w = w := fun w ↦ by
    apply Additive.toMul.injective; apply Subtype.ext
    change (1 : G) * (Additive.toMul w).1 * (1 : G)⁻¹ = (Additive.toMul w).1; group
  have hρU_mul : ∀ u₁ u₂ : ↥U, ∀ w : W, ρU (u₁ * u₂) w = ρU u₁ (ρU u₂ w) := fun u₁ u₂ w ↦ by
    apply Additive.toMul.injective; apply Subtype.ext
    change (u₁.1 * u₂.1) * (Additive.toMul w).1 * (u₁.1 * u₂.1)⁻¹ =
      u₁.1 * (u₂.1 * (Additive.toMul w).1 * u₂.1⁻¹) * u₁.1⁻¹; group
  have hρV_one : ∀ w : W, ρV 1 w = w := fun w ↦ by
    apply Additive.toMul.injective; apply Subtype.ext
    change (1 : G) * (Additive.toMul w).1 * (1 : G)⁻¹ = (Additive.toMul w).1; group
  have hρV_mul : ∀ v₁ v₂ : ↥V, ∀ w : W, ρV (v₁ * v₂) w = ρV v₁ (ρV v₂ w) := fun v₁ v₂ w ↦ by
    apply Additive.toMul.injective; apply Subtype.ext
    change (v₁.1 * v₂.1) * (Additive.toMul w).1 * (v₁.1 * v₂.1)⁻¹ =
      v₁.1 * (v₂.1 * (Additive.toMul w).1 * v₂.1⁻¹) * v₁.1⁻¹; group
  have hρ_comm : ∀ (u : ↥U) (v : ↥V) (w : W), ρU u (ρV v w) = ρV v (ρU u w) := by
    intro u v w
    apply Additive.toMul.injective; apply Subtype.ext
    exact comm_conj_on_abelian hLab hUnorm hVnorm hUV u.2 v.2 (Additive.toMul w).2
  have hρU_five : ∀ (u : ↥U) (w : W), ρU u (ρU u (ρU u (ρU u (ρU u w)))) = w := by
    intro u w
    have hpow : ρU (u ^ 5) w = w := by
      rw [show u ^ 5 = 1 from Subtype.ext (h5 u.1), hρU_one]
    simpa only [pow_succ, pow_zero, hρU_mul, hρU_one] using hpow
  have hρV_five : ∀ (v : ↥V) (w : W), ρV v (ρV v (ρV v (ρV v (ρV v w)))) = w := by
    intro v w
    have hpow : ρV (v ^ 5) w = w := by
      rw [show v ^ 5 = 1 from Subtype.ext (h5 v.1), hρV_one]
    simpa only [pow_succ, pow_zero, hρV_mul, hρV_one] using hpow
  have hρ_mixed_norm : ∀ (u : ↥U) (v : ↥V) (i j : Fin 5) (w : W),
      addNormFive ((homIter (ρU u) i.1).comp (homIter (ρV v) j.1)) w = 0 := by
    intro u v i j w
    let q : G := u.1 ^ i.1 * v.1 ^ j.1
    have hU_iter : ∀ (n : ℕ) (z : W),
        (Additive.toMul (homIter (ρU u) n z)).1 =
          u.1 ^ n * (Additive.toMul z).1 * (u.1 ^ n)⁻¹ := by
      intro n
      induction n with
      | zero => intro z; simp [homIter]
      | succ n ih =>
        intro z
        rw [homIter_succ]
        change u.1 * (Additive.toMul (homIter (ρU u) n z)).1 * u.1⁻¹ = _
        rw [ih z, pow_succ']; group
    have hV_iter : ∀ (n : ℕ) (z : W),
        (Additive.toMul (homIter (ρV v) n z)).1 =
          v.1 ^ n * (Additive.toMul z).1 * (v.1 ^ n)⁻¹ := by
      intro n
      induction n with
      | zero => intro z; simp [homIter]
      | succ n ih =>
        intro z
        rw [homIter_succ]
        change v.1 * (Additive.toMul (homIter (ρV v) n z)).1 * v.1⁻¹ = _
        rw [ih z, pow_succ']; group
    let γ := (homIter (ρU u) i.1).comp (homIter (ρV v) j.1)
    have hγ_one : ∀ z : W, (Additive.toMul (γ z)).1 = q * (Additive.toMul z).1 * q⁻¹ := by
      intro z; dsimp [γ, q]; rw [hU_iter i.1, hV_iter j.1]; group
    have hγ_pow : ∀ (m : ℕ) (z : W),
        (Additive.toMul (homIter γ m z)).1 = q ^ m * (Additive.toMul z).1 * (q ^ m)⁻¹ := by
      intro m
      induction m with
      | zero => intro z; simp [homIter]
      | succ m ih => intro z; rw [homIter_succ, hγ_one, ih z, pow_succ']; group
    apply Additive.toMul.injective; apply Subtype.ext
    change ((Additive.toMul w).1 * (Additive.toMul (homIter γ 1 w)).1 *
      (Additive.toMul (homIter γ 2 w)).1 * (Additive.toMul (homIter γ 3 w)).1 *
      (Additive.toMul (homIter γ 4 w)).1) = 1
    rw [hγ_pow 1 w, hγ_pow 2 w, hγ_pow 3 w, hγ_pow 4 w]
    let x := (Additive.toMul w).1
    have hxq : x * (q ^ 1 * x * (q ^ 1)⁻¹) * (q ^ 2 * x * (q ^ 2)⁻¹) *
        (q ^ 3 * x * (q ^ 3)⁻¹) * (q ^ 4 * x * (q ^ 4)⁻¹) = (x * q) ^ 5 * (q ^ 5)⁻¹ := by
      simp only [pow_succ, pow_zero, one_mul]; group
    rw [hxq, h5 (x * q), h5 q, inv_one, mul_one]
  have hL₃_in_sqU : ∀ x : G, ∀ hx : x ∈ L₃,
      Additive.ofMul (⟨x, hL₃_le hx⟩ : ↥L) ∈ sqDiffSpan ρU := by
    let D1 : AddSubgroup W → AddSubgroup W := fun M ↦
      AddSubgroup.closure {t : W | ∃ (u : ↥U) (m : W), m ∈ M ∧ t = ρU u m - m}
    have h1 : ∀ (S : Subgroup G) (hSL : S ≤ L) (M : AddSubgroup W),
        (∀ s : G, ∀ hs : s ∈ S, Additive.ofMul (⟨s, hSL hs⟩ : ↥L) ∈ M) →
        ∀ z : G, ∀ hz : z ∈ ⁅U, S⁆,
          Additive.ofMul (⟨z, ((Subgroup.commutator_mono le_rfl hSL).trans
            (hsubL U L le_rfl hUnorm)) hz⟩ : ↥L) ∈ D1 M := by
      intro S hSL M hSM z hz
      have hUS_le : ⁅U, S⁆ ≤ L :=
        (Subgroup.commutator_mono le_rfl hSL).trans (hsubL U L le_rfl hUnorm)
      suffices hpair : ∃ hLz : z ∈ L, Additive.ofMul (⟨z, hLz⟩ : ↥L) ∈ D1 M from hpair.2
      rw [Subgroup.commutator_def] at hz
      refine Subgroup.closure_induction
        (fun _ ⟨u, hu, s, hs, heq⟩ ↦ by
          subst heq
          have husL : ⁅u, s⁆ ∈ L := hUS_le (Subgroup.commutator_mem_commutator hu hs)
          refine ⟨husL, AddSubgroup.subset_closure ⟨⟨u, hu⟩, Additive.ofMul ⟨s, hSL hs⟩,
            hSM s hs, ?_⟩⟩
          apply Additive.toMul.injective; apply Subtype.ext
          change ⁅u, s⁆ = (u * s * u⁻¹) / s
          rw [div_eq_mul_inv]
          exact commutatorElement_def u s)
        ⟨L.one_mem, (D1 M).zero_mem⟩
        (fun a b _ _ ⟨haL, iha⟩ ⟨hbL, ihb⟩ ↦ ⟨L.mul_mem haL hbL, (D1 M).add_mem iha ihb⟩)
        (fun a _ ⟨haL, iha⟩ ↦ ⟨L.inv_mem haL, (D1 M).neg_mem iha⟩)
        hz
    have hstep1 := h1 L le_rfl ⊤ (fun _ _ ↦ trivial)
    have hstep2 := h1 L₁ hL₁_le (D1 ⊤) hstep1
    have hstep3 := h1 L₂ hL₂_le (D1 (D1 ⊤)) hstep2
    intro x hx
    have hx3 := hstep3 x hx
    have hle : D1 (D1 (D1 ⊤)) ≤ sqDiffSpan ρU := by
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨a, m2, hm2, rfl⟩
      change addDiff (ρU a) m2 ∈ sqDiffSpan ρU
      refine AddSubgroup.closure_induction
        (fun _ ⟨b, m1, hm1, heq1⟩ ↦ by
          subst heq1
          change addDiff (ρU a) (addDiff (ρU b) m1) ∈ sqDiffSpan ρU
          refine AddSubgroup.closure_induction
            (fun _ ⟨c, m0, _, heq0⟩ ↦ by
              subst heq0
              exact exponent_five_triple_diff_mem_sq_diff_span h5W ρU hρU_one hρU_mul a b c m0)
            (by rw [map_zero, map_zero]; exact (sqDiffSpan ρU).zero_mem)
            (fun p q _ _ ihp ihq ↦ by
              rw [map_add, map_add]; exact (sqDiffSpan ρU).add_mem ihp ihq)
            (fun p _ ihp ↦ by rw [map_neg, map_neg]; exact (sqDiffSpan ρU).neg_mem ihp)
            hm1)
        (by rw [map_zero]; exact (sqDiffSpan ρU).zero_mem)
        (fun p q _ _ ihp ihq ↦ by rw [map_add]; exact (sqDiffSpan ρU).add_mem ihp ihq)
        (fun p _ ihp ↦ by rw [map_neg]; exact (sqDiffSpan ρU).neg_mem ihp)
        hm2
    exact hle hx3
  have hkill_sqV : ∀ (v : ↥V) {w : W}, w ∈ sqDiffSpan ρU → addSqDiff (ρV v) w = 0 := by
    intro v w hw
    refine AddSubgroup.closure_induction
      (fun _ ⟨u, z, heq⟩ ↦ by
        subst heq
        exact exponent_five_mixed_norm_sq_mul_sq h5W (ρV v) (ρU u)
          (fun t ↦ (hρ_comm u v t).symm) (hρV_five v) (hρU_five u)
          (fun i j t ↦ by
            have hcomm_ij : ((homIter (ρV v) i.1).comp (homIter (ρU u) j.1)) =
                ((homIter (ρU u) j.1).comp (homIter (ρV v) i.1)) :=
              AddMonoidHom.ext fun s ↦ (homIter_comm (ρU u) (ρV v) (hρ_comm u v) j.1 i.1 s).symm
            rw [hcomm_ij]
            exact hρ_mixed_norm u v j i t)
          z)
      (map_zero _)
      (fun p q _ _ ihp ihq ↦ by rw [map_add, ihp, ihq, add_zero])
      (fun p _ ihp ↦ by rw [map_neg, ihp, neg_zero])
      hw
  let M₀ := sqDiffSpan ρU
  have hM₀_Vinv : ∀ (v : ↥V) {w : W}, w ∈ M₀ → ρV v w ∈ M₀ := by
    intro v w hw
    refine AddSubgroup.closure_induction
      (fun _ ⟨u, z, heq⟩ ↦ by
        subst heq
        simp only [map_add, map_sub]
        have h1 : ρV v (ρU u z) = ρU u (ρV v z) := (hρ_comm u v z).symm
        have h2 : ρV v (ρU u (ρU u z)) = ρU u (ρU u (ρV v z)) := by
          rw [← hρ_comm u v (ρU u z), ← hρ_comm u v z]
        rw [h2, h1]
        exact AddSubgroup.subset_closure ⟨u, ρV v z, rfl⟩)
      (by rw [map_zero]; exact M₀.zero_mem)
      (fun p q _ _ ihp ihq ↦ by rw [map_add]; exact M₀.add_mem ihp ihq)
      (fun p _ ihp ↦ by rw [map_neg]; exact M₀.neg_mem ihp)
      hw
  let ρV₀ : ↥V → (↥M₀ →+ ↥M₀) := fun v ↦
    { toFun := fun m ↦ ⟨ρV v m.1, hM₀_Vinv v m.2⟩
      map_zero' := Subtype.ext (map_zero (ρV v))
      map_add' := fun m₁ m₂ ↦ Subtype.ext (map_add (ρV v) m₁.1 m₂.1) }
  have hρV₀_one : ∀ m : ↥M₀, ρV₀ 1 m = m := fun m ↦ Subtype.ext (hρV_one m.1)
  have hρV₀_mul : ∀ v₁ v₂ : ↥V, ∀ m : ↥M₀, ρV₀ (v₁ * v₂) m = ρV₀ v₁ (ρV₀ v₂ m) :=
    fun v₁ v₂ m ↦ Subtype.ext (hρV_mul v₁ v₂ m.1)
  have h5M₀ : ∀ m : ↥M₀, (5 : ℕ) • m = 0 := fun m ↦ Subtype.ext (h5W m.1)
  have hsqV₀_bot : sqDiffSpan ρV₀ = ⊥ := by
    rw [eq_bot_iff]
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨v, m, rfl⟩
    exact Subtype.ext (hkill_sqV v m.2)
  have htriple_V₀ : ∀ (v₁ v₂ v₃ : ↥V) (m : ↥M₀),
      addDiff (ρV v₁) (addDiff (ρV v₂) (addDiff (ρV v₃) m.1)) = 0 := by
    intro v₁ v₂ v₃ m
    have hmem :=
      exponent_five_triple_diff_mem_sq_diff_span h5M₀ ρV₀ hρV₀_one hρV₀_mul v₁ v₂ v₃ m
    rw [hsqV₀_bot, AddSubgroup.mem_bot] at hmem
    exact congrArg Subtype.val hmem
  have hstepV : ∀ (S : Subgroup G) (hSL : S ≤ L)
      (P : W → Prop) (hP0 : P 0) (hPadd : ∀ a b, P a → P b → P (a + b))
      (hPneg : ∀ a, P a → P (-a)),
      (∀ s : G, ∀ hs : s ∈ S,
        ∀ v : ↥V, P (addDiff (ρV v) (Additive.ofMul ⟨s, hSL hs⟩))) →
      ∀ z : G, ∀ hz : z ∈ ⁅V, S⁆,
        P (Additive.ofMul ⟨z, ((Subgroup.commutator_mono le_rfl hSL).trans
          (hsubL V L le_rfl hVnorm)) hz⟩) := by
    intro S hSL P hP0 hPadd hPneg hS z hz
    have hVS_le : ⁅V, S⁆ ≤ L :=
      (Subgroup.commutator_mono le_rfl hSL).trans (hsubL V L le_rfl hVnorm)
    suffices hpair : ∃ hLz : z ∈ L, P (Additive.ofMul ⟨z, hLz⟩) from hpair.2
    rw [Subgroup.commutator_def] at hz
    refine Subgroup.closure_induction
      (fun _ ⟨v, hv, s, hs, heq⟩ ↦ by
        subst heq
        refine ⟨hVS_le (Subgroup.commutator_mem_commutator hv hs), ?_⟩
        have heq2 : (Additive.ofMul
            (⟨⁅v, s⁆, hVS_le (Subgroup.commutator_mem_commutator hv hs)⟩ : ↥L) : W) =
            addDiff (ρV ⟨v, hv⟩) (Additive.ofMul ⟨s, hSL hs⟩) := by
          apply Additive.toMul.injective; apply Subtype.ext
          change ⁅v, s⁆ = (v * s * v⁻¹) / s
          rw [div_eq_mul_inv]
          exact commutatorElement_def v s
        rw [heq2]
        exact hS s hs ⟨v, hv⟩)
      ⟨L.one_mem, hP0⟩
      (fun a b _ _ ⟨haL, iha⟩ ⟨hbL, ihb⟩ ↦ ⟨L.mul_mem haL hbL, hPadd _ _ iha ihb⟩)
      (fun a _ ⟨haL, iha⟩ ↦ ⟨L.inv_mem haL, hPneg _ iha⟩)
      hz
  have hK₂_P : ∀ z : G, ∀ hz : z ∈ K₂, ∀ v₁ v₂ : ↥V,
      addDiff (ρV v₁) (addDiff (ρV v₂) (Additive.ofMul ⟨z, hK₂_le hz⟩)) = 0 := by
    intro z hz v₁ v₂
    exact hstepV L₃ hL₃_le
      (fun w ↦ addDiff (ρV v₁) (addDiff (ρV v₂) w) = 0)
      (by simp)
      (fun a b ha hb ↦ by rw [map_add, map_add, ha, hb, add_zero])
      (fun a ha ↦ by rw [map_neg, map_neg, ha, neg_zero])
      (fun s hs v₃ ↦ htriple_V₀ v₁ v₂ v₃ ⟨Additive.ofMul ⟨s, hL₃_le hs⟩, hL₃_in_sqU s hs⟩)
      z hz
  let K₃ := ⁅V, K₂⁆
  have hK₃_le : K₃ ≤ L :=
    (Subgroup.commutator_mono le_rfl hK₂_le).trans (hsubL V L le_rfl hVnorm)
  have hK₃_P : ∀ z : G, ∀ hz : z ∈ K₃, ∀ v₁ : ↥V,
      addDiff (ρV v₁) (Additive.ofMul ⟨z, hK₃_le hz⟩) = 0 := by
    intro z hz v₁
    exact hstepV K₂ hK₂_le
      (fun w ↦ addDiff (ρV v₁) w = 0)
      (by simp)
      (fun a b ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun a ha ↦ by rw [map_neg, ha, neg_zero])
      (fun s hs v₂ ↦ hK₂_P s hs v₁ v₂)
      z hz
  have hK₄_P : ∀ z : G, ∀ hz : z ∈ ⁅V, K₃⁆,
      (Additive.ofMul (⟨z, ((Subgroup.commutator_mono le_rfl hK₃_le).trans
        (hsubL V L le_rfl hVnorm)) hz⟩ : ↥L) : W) = 0 := by
    intro z hz
    exact hstepV K₃ hK₃_le
      (fun w ↦ w = 0)
      rfl
      (fun a b ha hb ↦ by rw [ha, hb, add_zero])
      (fun a ha ↦ by rw [ha, neg_zero])
      (fun s hs v₁ ↦ hK₃_P s hs v₁)
      z hz
  intro z hz
  have h1 : (⟨z, ((Subgroup.commutator_mono le_rfl hK₃_le).trans
      (hsubL V L le_rfl hVnorm)) hz⟩ : ↥L) = 1 :=
    Additive.ofMul.injective (hK₄_P z hz)
  exact Subgroup.mem_bot.mpr (congrArg Subtype.val h1)

/-- **Commutator of Two Perfect Subgroups is Perfect** (`ThreeShifts.md` §6, `TS302.3`): In any
group `G` of exponent dividing `5`, if `U, V ≤ G` are perfect (`⁅U, U⁆ = U` and `⁅V, V⁆ = V`),
then `⁅U, V⁆` is perfect (`⁅⁅U, V⁆, ⁅U, V⁆⁆ = ⁅U, V⁆`). -/
theorem exponent_five_perfect_commutator_perfect {G : Type*} [Group G]
    (h5 : IsExponentFive G) (U V : Subgroup G)
    (hU : ⁅U, U⁆ = U) (hV : ⁅V, V⁆ = V) :
    ⁅⁅U, V⁆, ⁅U, V⁆⁆ = ⁅U, V⁆ := by
  let C := ⁅U, V⁆
  let C' := ⁅C, C⁆
  have hC'leC : C' ≤ C := by
    dsimp only [C']
    rw [Subgroup.commutator_def, Subgroup.closure_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [commutatorElement_def]
    exact C.mul_mem (C.mul_mem (C.mul_mem ha hb) (C.inv_mem ha)) (C.inv_mem hb)
  refine le_antisymm hC'leC ?_
  have hUnormC : ∀ u ∈ U, ∀ c ∈ C, u * c * u⁻¹ ∈ C :=
    fun u hu _ hc ↦ comm_normal_in_left U V u hu hc
  have hVnormC : ∀ v ∈ V, ∀ c ∈ C, v * c * v⁻¹ ∈ C :=
    fun v hv _ hc ↦ comm_normal_in_right U V v hv hc
  have hconj_C' : ∀ (g : G), (∀ c ∈ C, g * c * g⁻¹ ∈ C) → ∀ z ∈ C', g * z * g⁻¹ ∈ C' := by
    intro g hgn z hz
    dsimp only [C'] at hz ⊢
    rw [Subgroup.commutator_def] at hz ⊢
    refine Subgroup.closure_induction
      (fun _ ⟨a, ha, b, hb, heq⟩ ↦ by
        subst heq
        rw [show g * ⁅a, b⁆ * g⁻¹ = ⁅g * a * g⁻¹, g * b * g⁻¹⁆ by
          simp only [commutatorElement_def]; group]
        exact Subgroup.subset_closure ⟨_, hgn a ha, _, hgn b hb, rfl⟩)
      (by simp)
      (fun x y _ _ ihx ihy ↦ by
        rw [show g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) by group]
        exact Subgroup.mul_mem _ ihx ihy)
      (fun x _ ihx ↦ by
        rw [show g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ by group]
        exact Subgroup.inv_mem _ ihx)
      hz
  have hUnormC' : ∀ u ∈ U, ∀ z ∈ C', u * z * u⁻¹ ∈ C' :=
    fun u hu ↦ hconj_C' u (hUnormC u hu)
  have hVnormC' : ∀ v ∈ V, ∀ z ∈ C', v * z * v⁻¹ ∈ C' :=
    fun v hv ↦ hconj_C' v (hVnormC v hv)
  have hCnormC' : ∀ c ∈ C, ∀ z ∈ C', c * z * c⁻¹ ∈ C' :=
    fun c hc _ hz ↦ comm_normal_in_left C C c hc hz
  let N : Subgroup G :=
    { carrier := {g : G | (∀ z ∈ C', g * z * g⁻¹ ∈ C') ∧ (∀ z ∈ C', g⁻¹ * z * g ∈ C')}
      one_mem' := ⟨fun _ hz ↦ by simpa using hz, fun _ hz ↦ by simpa using hz⟩
      mul_mem' := fun {a b} ha hb ↦
        ⟨fun z hz ↦ by
          rw [show (a * b) * z * (a * b)⁻¹ = a * (b * z * b⁻¹) * a⁻¹ by group]
          exact ha.1 _ (hb.1 z hz),
         fun z hz ↦ by
          rw [show (a * b)⁻¹ * z * (a * b) = b⁻¹ * (a⁻¹ * z * a) * b by group]
          exact hb.2 _ (ha.2 z hz)⟩
      inv_mem' := fun {a} ha ↦
        ⟨fun z hz ↦ by simpa only [inv_inv] using ha.2 z hz,
         fun z hz ↦ by simpa only [inv_inv] using ha.1 z hz⟩ }
  have hU_le_N : U ≤ N := fun u hu ↦
    ⟨hUnormC' u hu, fun z hz ↦ by simpa only [inv_inv] using hUnormC' u⁻¹ (U.inv_mem hu) z hz⟩
  have hV_le_N : V ≤ N := fun v hv ↦
    ⟨hVnormC' v hv, fun z hz ↦ by simpa only [inv_inv] using hVnormC' v⁻¹ (V.inv_mem hv) z hz⟩
  have hC_le_N : C ≤ N := fun c hc ↦
    ⟨hCnormC' c hc, fun z hz ↦ by simpa only [inv_inv] using hCnormC' c⁻¹ (C.inv_mem hc) z hz⟩
  let K₀ : Subgroup ↥N := C'.subgroupOf N
  have _ : K₀.Normal := ⟨fun k hk n ↦ n.2.1 k.1 hk⟩
  let π : ↥N →* (↥N ⧸ K₀) := QuotientGroup.mk' K₀
  have h5Q : IsExponentFive (↥N ⧸ K₀) := by
    intro q
    obtain ⟨n, rfl⟩ := QuotientGroup.mk'_surjective K₀ q
    rw [← map_pow, show n ^ 5 = 1 from Subtype.ext (h5 n.1), map_one]
  let UN : Subgroup ↥N := U.subgroupOf N
  let VN : Subgroup ↥N := V.subgroupOf N
  let CN : Subgroup ↥N := C.subgroupOf N
  let UQ := UN.map π
  let VQ := VN.map π
  let LQ := CN.map π
  have hUN_map : UN.map N.subtype = U := by
    simpa [UN] using Subgroup.map_subgroupOf_eq_of_le hU_le_N
  have hVN_map : VN.map N.subtype = V := by
    simpa [VN] using Subgroup.map_subgroupOf_eq_of_le hV_le_N
  have hUN_perf : ⁅UN, UN⁆ = UN := by
    apply Subgroup.map_subtype_inj.mp
    rw [Subgroup.map_commutator, hUN_map, hU]
  have hVN_perf : ⁅VN, VN⁆ = VN := by
    apply Subgroup.map_subtype_inj.mp
    rw [Subgroup.map_commutator, hVN_map, hV]
  have hUQ_perf : ⁅UQ, UQ⁆ = UQ := by
    dsimp [UQ]; rw [← Subgroup.map_commutator, hUN_perf]
  have hVQ_perf : ⁅VQ, VQ⁆ = VQ := by
    dsimp [VQ]; rw [← Subgroup.map_commutator, hVN_perf]
  have hUV_CN : ⁅UN, VN⁆ ≤ CN := by
    rw [Subgroup.commutator_def, Subgroup.closure_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    exact Subgroup.commutator_mem_commutator hu hv
  have hUVQ : ⁅UQ, VQ⁆ ≤ LQ := by
    dsimp [UQ, VQ, LQ]; rw [← Subgroup.map_commutator]; exact Subgroup.map_mono hUV_CN
  have hLQ_ab : ∀ x ∈ LQ, ∀ y ∈ LQ, x * y = y * x := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    apply eq_of_div_eq_one
    have hdiv : π a * π b / (π b * π a) = π ⁅a, b⁆ := by
      simp only [commutatorElement_def, div_eq_mul_inv, map_mul, map_inv]; group
    rw [hdiv, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact Subgroup.commutator_mem_commutator ha hb
  have hUQ_norm : ∀ u ∈ UQ, ∀ x ∈ LQ, u * x * u⁻¹ ∈ LQ := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨c, hc, rfl⟩
    refine ⟨⟨u.1 * c.1 * u.1⁻¹, hC_le_N (hUnormC u.1 hu c.1 hc)⟩, hUnormC u.1 hu c.1 hc, ?_⟩
    change π (u * c * u⁻¹) = π u * π c * (π u)⁻¹
    simp only [map_mul, map_inv]
  have hVQ_norm : ∀ v ∈ VQ, ∀ x ∈ LQ, v * x * v⁻¹ ∈ LQ := by
    rintro _ ⟨v, hv, rfl⟩ _ ⟨c, hc, rfl⟩
    refine ⟨⟨v.1 * c.1 * v.1⁻¹, hC_le_N (hVnormC v.1 hv c.1 hc)⟩, hVnormC v.1 hv c.1 hc, ?_⟩
    change π (v * c * v⁻¹) = π v * π c * (π v)⁻¹
    simp only [map_mul, map_inv]
  have htriv := exponent_five_second_derived_comm_on_abelian_trivial h5Q UQ VQ LQ
    hLQ_ab hUQ_norm hVQ_norm hUVQ
  rw [hUQ_perf, hUQ_perf, hVQ_perf, hVQ_perf] at htriv
  change ⁅U, V⁆ ≤ C'
  rw [Subgroup.commutator_def, Subgroup.closure_le]
  rintro _ ⟨u, hu, v, hv, rfl⟩
  let uN : ↥N := ⟨u, hU_le_N hu⟩
  let vN : ↥N := ⟨v, hV_le_N hv⟩
  have hmem : π ⁅uN, vN⁆ ∈ ⁅UQ, VQ⁆ := by
    rw [map_commutatorElement]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_map_of_mem π hu)
      (Subgroup.mem_map_of_mem π hv)
  rw [htriv, Subgroup.mem_bot] at hmem
  exact (QuotientGroup.eq_one_iff ⁅uN, vN⁆).mp hmem

end SecondDerivedAndPerfectCommutator

/-! ## Section 2: Commuting-Translate `2`-Engel & Two Centralizations Force All Five -/

section TwoCentralizations

private abbrev rCj {G : Type*} [Group G] (a b : G) : G := b⁻¹ * a * b
private abbrev rCm {G : Type*} [Group G] (a b : G) : G := a⁻¹ * rCj a b

private lemma rCj_comm {G : Type*} [Group G] {a b : G} (h : Commute a b) (t : G) :
    Commute (rCj a t) (rCj b t) := by
  change (t⁻¹ * a * t) * (t⁻¹ * b * t) = (t⁻¹ * b * t) * (t⁻¹ * a * t)
  calc (t⁻¹ * a * t) * (t⁻¹ * b * t) = t⁻¹ * (a * b) * t := by group
    _ = t⁻¹ * (b * a) * t := by rw [h.eq]
    _ = (t⁻¹ * b * t) * (t⁻¹ * a * t) := by group

private lemma comm_rCm {G : Type*} [Group G] {x u v : G}
    (hu : Commute x u) (hv : Commute x v) : Commute x (rCm u v) :=
  hu.inv_right.mul_right ((hv.inv_right.mul_right hu).mul_right hv)

private lemma rCm_one_iff {G : Type*} [Group G] {u v : G} : rCm u v = 1 ↔ Commute u v := by
  dsimp [rCm, rCj]
  constructor
  · intro h
    change u * v = v * u
    have h1 := congrArg (fun z ↦ v * u * z) h
    simpa only [mul_assoc, mul_inv_cancel_left, mul_one] using h1
  · intro h
    calc u⁻¹ * (v⁻¹ * u * v) = u⁻¹ * (v⁻¹ * (u * v)) := by group
      _ = u⁻¹ * (v⁻¹ * (v * u)) := by rw [h.eq]
      _ = 1 := by group

private lemma rCm_mul_left {G : Type*} [Group G] (u₁ u₂ v : G) :
    rCm (u₁ * u₂) v = rCj (rCm u₁ v) u₂ * rCm u₂ v := by
  dsimp [rCm, rCj]; group

private lemma rCm_prod_right {G : Type*} [Group G] (u v w : G) (h : Commute (rCm u v) w) :
    rCm u (v * w) = rCm u w * rCm u v := by
  have hfix : rCj (rCm u v) w = rCm u v := by
    dsimp [rCj]
    calc w⁻¹ * rCm u v * w = w⁻¹ * (rCm u v * w) := by group
      _ = w⁻¹ * (w * rCm u v) := by rw [h.eq]
      _ = rCm u v := by group
  calc rCm u (v * w) = rCm u w * rCj (rCm u v) w := by dsimp [rCm, rCj]; group
    _ = rCm u w * rCm u v := by rw [hfix]

private lemma fib_commuting_five {G : Type*} [Group G] (h5 : IsExponentFive G) (t x : G)
    (hadj : Commute x (rCj x t)) :
    ∀ (i j : ℕ), i < 5 → j < 5 → Commute (rCj x (t ^ i)) (rCj x (t ^ j)) := by
  let r : ℕ → G := fun k ↦ rCj x (t ^ k)
  have hstep : ∀ k, rCj (r k) t = r (k + 1) := by
    intro k; dsimp [r, rCj]; rw [pow_succ']; group
  have hr5 : r 5 = r 0 := by
    dsimp [r, rCj]; rw [h5 t]; simp
  have h01 : Commute (r 0) (r 1) := by
    simpa [r, rCj] using hadj
  have h12 : Commute (r 1) (r 2) := by
    simpa only [hstep 0, hstep 1] using rCj_comm h01 t
  have h23 : Commute (r 2) (r 3) := by
    simpa only [hstep 1, hstep 2] using rCj_comm h12 t
  have h34 : Commute (r 3) (r 4) := by
    simpa only [hstep 2, hstep 3] using rCj_comm h23 t
  have h40 : Commute (r 4) (r 0) := by
    have h45 := rCj_comm h34 t
    rwa [hstep 3, hstep 4, hr5] at h45
  have hnorm_z : ∀ z : G, z * rCj z t * rCj z (t ^ 2) * rCj z (t ^ 3) * rCj z (t ^ 4) = 1 := by
    intro z
    calc z * rCj z t * rCj z (t ^ 2) * rCj z (t ^ 3) * rCj z (t ^ 4)
        = (z * t⁻¹) ^ 5 * t ^ 5 := by
          dsimp [rCj]; simp only [pow_succ, pow_zero, one_mul]; group
      _ = 1 := by rw [h5 (z * t⁻¹), h5 t, one_mul]
  have hn1 : r 0 * r 1 * r 2 * r 3 * r 4 = 1 := by
    simpa [r, rCj] using hnorm_z x
  have hn2 : (r 0) ^ 2 * (r 1) ^ 2 * (r 2) ^ 2 * (r 3) ^ 2 * (r 4) ^ 2 = 1 := by
    have hsq : ∀ k, (r k) ^ 2 = rCj (x ^ 2) (t ^ k) := by
      intro k; dsimp [r, rCj]; rw [sq, sq]; group
    rw [hsq 0, hsq 1, hsq 2, hsq 3, hsq 4]
    simpa [rCj] using hnorm_z (x ^ 2)
  have hbd : Commute (r 1) (r 3) := by
    let u := r 0 * r 1
    let v := r 2 * r 3
    have hp : u * v * r 4 = 1 := by dsimp [u, v]; simpa only [mul_assoc] using hn1
    have hq : u ^ 2 * v ^ 2 * (r 4) ^ 2 = 1 := by
      dsimp [u, v]
      rw [h01.mul_pow, h23.mul_pow]
      simpa only [mul_assoc] using hn2
    have huv_eq : u ^ 2 * v ^ 2 = (u * v) ^ 2 := by
      have e1 : u * v = (r 4)⁻¹ := eq_inv_of_mul_eq_one_left hp
      have e2 : u ^ 2 * v ^ 2 = ((r 4) ^ 2)⁻¹ := eq_inv_of_mul_eq_one_left hq
      rw [e1, inv_pow, e2]
    have huv : Commute u v := by
      rw [sq, sq, sq] at huv_eq
      exact mul_right_cancel (mul_left_cancel
        (show u * (u * v * v) = u * (v * u * v) by simpa only [mul_assoc] using huv_eq))
    have hall : Commute (r 0) (u * v) := by
      rw [eq_inv_of_mul_eq_one_left hp]
      exact h40.symm.inv_right
    have hav : Commute (r 0) v := by
      have hu0 : Commute (r 0) u := (Commute.refl (r 0)).mul_right h01
      simpa only [u, inv_mul_cancel_left] using hu0.inv_right.mul_right hall
    have hvb : Commute v (r 1) := by
      simpa only [u, inv_mul_cancel_left] using hav.symm.inv_right.mul_right huv.symm
    simpa only [v, inv_mul_cancel_left] using h12.inv_right.mul_right hvb.symm
  have h24 : Commute (r 2) (r 4) := by
    simpa only [hstep 1, hstep 3] using rCj_comm hbd t
  have h30 : Commute (r 3) (r 0) := by
    have h35 := rCj_comm h24 t
    rwa [hstep 2, hstep 4, hr5] at h35
  have h41 : Commute (r 4) (r 1) := by
    simpa only [hstep 3, hstep 0] using rCj_comm h30 t
  have h02 : Commute (r 0) (r 2) := by
    have h52 := rCj_comm h41 t
    rwa [hstep 4, hr5, hstep 1] at h52
  intro i j hi hj
  interval_cases i <;> interval_cases j <;>
    first
    | exact Commute.refl _
    | assumption
    | (apply Commute.symm; assumption)

/-- **Pure-Mathlib Commuting-Translate `2`-Engel Theorem** (`CommutingShifts.lean` `engel`,
`ConjugationTests.md` §2): In any group `G` of exponent dividing `5`, if `D ≤ G` commutes with one
conjugate `t⁻¹ D t` (`∀ a ∈ D, ∀ b ∈ D, Commute a (t⁻¹ * b * t)`), then `D` is `2`-Engel
(`∀ x ∈ D, ∀ y ∈ D, Commute x ⁅x, y⁆`). -/
theorem commuting_translate_two_engel {G : Type*} [Group G] (h5 : IsExponentFive G)
    (D : Subgroup G) (t : G) (hadj : ∀ a ∈ D, ∀ b ∈ D, Commute a (t⁻¹ * b * t)) :
    ∀ x ∈ D, ∀ y ∈ D, Commute x ⁅x, y⁆ := by
  let r : G → ℕ → G := fun z k ↦ rCj z (t ^ k)
  have hnorm : ∀ z : G, r z 4 * r z 3 * r z 2 * r z 1 * z = 1 := by
    intro z
    calc r z 4 * r z 3 * r z 2 * r z 1 * z
        = (t ^ 5)⁻¹ * (t * z) ^ 5 := by
          dsimp [r, rCj]; simp only [pow_succ, pow_zero, one_mul]; group
      _ = 1 := by rw [h5 t, h5 (t * z), inv_one, one_mul]
  have hnext : ∀ {a b : G}, Commute a (rCj b t) → ∀ k, Commute (r a k) (r b (k + 1)) := by
    intro a b hp k
    have hg := rCj_comm hp (t ^ k)
    have hsh : rCj (rCj b t) (t ^ k) = r b (k + 1) := by
      dsimp [r, rCj]; rw [pow_succ']; group
    rwa [hsh] at hg
  have hlast : ∀ {a b : G}, Commute a (rCj b t) → Commute (r a 4) b := by
    intro a b hp
    have hg := hnext hp 4
    have hr5 : r b 5 = b := by dsimp [r, rCj]; rw [h5 t]; simp
    rwa [hr5] at hg
  have hflipProd : ∀ {x y u v : G}, Commute x u → Commute y v →
      Commute (x * y⁻¹) (u * v⁻¹) → rCm u y = rCm x v := by
    intro x y u v hp hq he
    calc rCm u y = u⁻¹ * x⁻¹ * ((x * y⁻¹) * (u * v⁻¹)) * (v * y) := by dsimp [rCm, rCj]; group
      _ = u⁻¹ * x⁻¹ * ((u * v⁻¹) * (x * y⁻¹)) * (v * y) := by rw [he.eq]
      _ = x⁻¹ * u⁻¹ * ((u * v⁻¹) * (x * y⁻¹)) * (y * v) := by
          rw [hp.inv_left.inv_right.symm.eq, hq.symm.eq]
      _ = rCm x v := by dsimp [rCm, rCj]; group
  have hflipPair : ∀ {x y : G}, x ∈ D → y ∈ D → ∀ i, i < 5 →
      rCm (r x i) y = rCm x (r y i) := by
    intro x y hx hy i hi
    have hf : ∀ z ∈ D, Commute z (r z i) := fun z hz ↦ by
      simpa [r, rCj] using fib_commuting_five h5 t z (hadj z hz z hz) 0 i (by decide) hi
    apply hflipProd (hf x hx) (hf y hy)
    have hmul : r x i * (r y i)⁻¹ = r (x * y⁻¹) i := by dsimp [r, rCj]; group
    rw [hmul]
    exact hf (x * y⁻¹) (D.mul_mem hx (D.inv_mem hy))
  have hfixed : ∀ {x y u v : G}, rCm u y = rCm x v → rCm (u * u) y = rCm (x * x) v →
      Commute (rCm x v) (u * x⁻¹) := by
    intro x y u v he he'
    rw [rCm_mul_left, rCm_mul_left, he] at he'
    have hf := mul_right_cancel he'
    have hg : rCj (rCm x v) (u * x⁻¹) = rCm x v := by
      have hcomp : rCj (rCm x v) (u * x⁻¹) = rCj (rCj (rCm x v) u) x⁻¹ := by
        dsimp [rCj]; group
      rw [hcomp, hf]; dsimp [rCj]; group
    exact rCm_one_iff.mp (by rw [rCm, hg, inv_mul_cancel])
  have hisolate : ∀ {x z u : G}, Commute z (u * x⁻¹) → Commute z (u * x) → Commute z x := by
    intro x z u hv hw
    have hf : (u * x⁻¹)⁻¹ * (u * x) = x ^ 2 := by rw [sq]; group
    have hg := hv.inv_right.mul_right hw
    rw [hf] at hg
    have hq := hg.pow_right 3
    rwa [← pow_mul, show 2 * 3 = 5 + 1 from rfl, pow_succ, h5 x, one_mul] at hq
  have hcross : ∀ {x y : G}, x ∈ D → y ∈ D → ∀ i, (i = 2 ∨ i = 3) →
      Commute x (rCm x (r y i)) := by
    intro x y hx hy i hi
    have ih : i < 5 := by rcases hi with rfl | rfl <;> decide
    have he := hflipPair hx hy i ih
    have hf := hflipPair (D.mul_mem hx hx) hy i ih
    have hrr : r (x * x) i = r x i * r x i := by dsimp [r, rCj]; group
    rw [hrr] at hf
    have hs := fib_commuting_five h5 t x (hadj x hx x hx)
    have hs_eq : ∀ a b, a < 5 → b < 5 → r x a * r x b = r x b * r x a :=
      fun a b ha hb ↦ (hs a b ha hb).eq
    have hf1 : Commute (r x 1) y := by
      simpa only [r, pow_one] using (hadj y hy x hx).symm
    have hf4 : Commute (r x 4) y := hlast (hadj x hx y hy)
    have hc1 : Commute (r x 1) (rCm (r x i) y) := comm_rCm (hs 1 i (by decide) ih) hf1
    have hc4 : Commute (r x 4) (rCm (r x i) y) := comm_rCm (hs 4 i (by decide) ih) hf4
    rw [he] at hc1 hc4
    refine (hisolate (hfixed he hf) ?_).symm
    have hn := hnorm x
    rcases hi with rfl | rfl
    · have hc3 : Commute (r x 3) (rCm x (r y 2)) := by
        have hx3 : Commute (r x 3) x := by
          simpa [r, rCj] using hs 3 0 (by decide) (by decide)
        exact comm_rCm hx3 (hnext (hadj y hy x hx) 2).symm
      have hn' : (r x 4 * r x 3 * r x 1) * (r x 2 * x) = 1 := by
        calc (r x 4 * r x 3 * r x 1) * (r x 2 * x)
            = r x 4 * r x 3 * (r x 1 * r x 2) * x := by group
          _ = r x 4 * r x 3 * r x 2 * r x 1 * x := by rw [hs_eq 1 2 (by decide) (by decide)]; group
          _ = 1 := hn
      rw [eq_inv_of_mul_eq_one_right hn']
      exact ((hc4.mul_left hc3).mul_left hc1).inv_left.symm
    · have hc2 : Commute (r x 2) (rCm x (r y 3)) := by
        have hx2 : Commute (r x 2) x := by
          simpa [r, rCj] using hs 2 0 (by decide) (by decide)
        exact comm_rCm hx2 (hnext (hadj x hx y hy) 2)
      have hn' : (r x 4 * r x 2 * r x 1) * (r x 3 * x) = 1 := by
        calc (r x 4 * r x 2 * r x 1) * (r x 3 * x)
            = r x 4 * r x 2 * (r x 1 * r x 3) * x := by group
          _ = r x 4 * (r x 2 * r x 3) * r x 1 * x := by
              rw [hs_eq 1 3 (by decide) (by decide)]; group
          _ = r x 4 * r x 3 * r x 2 * r x 1 * x := by rw [hs_eq 2 3 (by decide) (by decide)]; group
          _ = 1 := hn
      rw [eq_inv_of_mul_eq_one_right hn']
      exact ((hc4.mul_left hc2).mul_left hc1).inv_left.symm
  intro x hx y hy
  have hn : r y 4 * r y 3 * r y 2 * r y 1 = y⁻¹ := eq_inv_of_mul_eq_one_left (hnorm y)
  have hf1 : Commute x (r y 1) := by simpa only [r, pow_one] using hadj x hx y hy
  have hf4 : Commute x (r y 4) := (hlast (hadj y hy x hx)).symm
  have hs := fib_commuting_five h5 t y (hadj y hy y hy)
  have hm : Commute (rCm x (r y 3)) (r y 2) := by
    rw [← hflipPair hx hy 3 (by decide)]
    have hy2 : Commute (r y 2) y := by simpa [r, rCj] using hs 2 0 (by decide) (by decide)
    exact (comm_rCm (hnext (hadj y hy x hx) 2) hy2).symm
  have hcf : Commute (rCm x (r y 3)) (r y 1) :=
    (comm_rCm hf1.symm (hs 1 3 (by decide) (by decide))).symm
  have hcg : Commute (rCm x (r y 2)) (r y 1) :=
    (comm_rCm hf1.symm (hs 1 2 (by decide) (by decide))).symm
  have hz : rCm x (r y 4 * r y 3) = rCm x (r y 3) := by
    rw [rCm_prod_right x _ _ (by rw [rCm_one_iff.mpr hf4]; exact Commute.one_left _),
      rCm_one_iff.mpr hf4, mul_one]
  have he : rCm x (r y 4 * r y 3 * r y 2) = rCm x (r y 2) * rCm x (r y 3) := by
    rw [rCm_prod_right x _ _ (by rw [hz]; exact hm), hz]
  have hu : Commute x (rCm x y⁻¹) := by
    rw [← hn, rCm_prod_right x _ _ (by rw [he]; exact hcg.mul_left hcf), he,
      rCm_one_iff.mpr hf1, one_mul]
    exact (hcross hx hy 2 (.inl rfl)).mul_right (hcross hx hy 3 (.inr rfl))
  have hv : Commute x (y * x * y⁻¹) := by
    have hv0 := (Commute.refl x).mul_right hu
    have hsimp : x * rCm x y⁻¹ = y * x * y⁻¹ := by dsimp [rCm, rCj]; group
    rwa [hsimp] at hv0
  have hdef : ⁅x, y⁆ = x * (y * x * y⁻¹)⁻¹ := by simp only [commutatorElement_def]; group
  rw [hdef]
  exact (Commute.refl x).mul_right hv.inv_right

/-- **Two Consecutive Centralizations Force All Five** (`ConjugationTests.md` §2): In any group
`G` of exponent dividing `5`, if `H ≤ G` is perfect (`⁅H, H⁆ = H`) and `y : G` centralizes both
`H` and `g⁻¹ H g`, then `y` centralizes `(g ^ k)⁻¹ H (g ^ k)` for all `k : ℕ`. -/
theorem exponent_five_two_centralizations_consec {G : Type*} [Group G] (h5 : IsExponentFive G)
    (H : Subgroup G) (hH : ⁅H, H⁆ = H) (g y : G)
    (hy0 : ∀ h ∈ H, Commute y h)
    (hy1 : ∀ h ∈ H, Commute y (g⁻¹ * h * g)) :
    ∀ (k : ℕ), ∀ h ∈ H, Commute y ((g ^ k)⁻¹ * h * g ^ k) := by
  have step2 : ∀ (y₀ : G),
      (∀ h ∈ H, Commute y₀ h) →
      (∀ h ∈ H, Commute y₀ (g⁻¹ * h * g)) →
      ∀ h ∈ H, Commute y₀ ((g ^ 2)⁻¹ * h * g ^ 2) := by
    intro y₀ hz0 hz1
    let sh : G → ℕ → G := fun x m ↦ rCj x (g ^ m)
    have hsh_step : ∀ (x : G) (m : ℕ), rCj (sh x m) g = sh x (m + 1) := by
      intro x m; dsimp [sh, rCj]; rw [pow_succ']; group
    have hsh_back : ∀ (x : G) (m : ℕ), rCj (sh x (m + 1)) g⁻¹ = sh x m := by
      intro x m; dsimp [sh, rCj]; rw [pow_succ']; group
    have hsh_mul : ∀ (a b : G) (m : ℕ), sh (a * b) m = sh a m * sh b m := by
      intro a b m; dsimp [sh, rCj]; group
    have hsh_inv : ∀ (a : G) (m : ℕ), sh a⁻¹ m = (sh a m)⁻¹ := by
      intro a m; dsimp [sh, rCj]; group
    have norm_ident : ∀ (z : G),
        (∀ h ∈ H, Commute z h) →
        (∀ h ∈ H, Commute z (sh h 1)) →
        ∀ h ∈ H, rCm (sh h 2) z = rCm (sh h⁻¹ 3) (sh z 4)⁻¹ := by
      intro z hcz0 hcz1 h hh
      let w := (sh z 4)⁻¹
      let t := g * z
      have hnorm_g : sh h 0 * sh h 1 * sh h 2 * sh h 3 * sh h 4 = 1 := by
        calc sh h 0 * sh h 1 * sh h 2 * sh h 3 * sh h 4
            = (h * g⁻¹) ^ 5 * g ^ 5 := by
              dsimp [sh, rCj]; simp only [pow_succ, pow_zero, one_mul]; group
          _ = 1 := by rw [h5 (h * g⁻¹), h5 g, one_mul]
      have hnorm_t : rCj h (t ^ 0) * rCj h (t ^ 1) * rCj h (t ^ 2) *
          rCj h (t ^ 3) * rCj h (t ^ 4) = 1 := by
        calc rCj h (t ^ 0) * rCj h (t ^ 1) * rCj h (t ^ 2) * rCj h (t ^ 3) * rCj h (t ^ 4)
            = (h * t⁻¹) ^ 5 * t ^ 5 := by
              dsimp [rCj]; simp only [pow_succ, pow_zero, one_mul]; group
          _ = 1 := by rw [h5 (h * t⁻¹), h5 t, one_mul]
      have ht0 : rCj h (t ^ 0) = sh h 0 := by simp [sh, rCj]
      have ht1 : rCj h (t ^ 1) = sh h 1 := by
        have hc1 : g⁻¹ * h * g * z = z * (g⁻¹ * h * g) := by
          simpa [sh, rCj] using (hcz1 h hh).symm.eq
        dsimp [t, sh, rCj]; rw [pow_one, pow_one]
        calc (g * z)⁻¹ * h * (g * z) = z⁻¹ * (g⁻¹ * h * g * z) := by group
          _ = z⁻¹ * (z * (g⁻¹ * h * g)) := by rw [hc1]
          _ = g⁻¹ * h * g := by group
      have ht2 : rCj h (t ^ 2) = rCj (sh h 2) z := by
        have hc : rCj h (t ^ 2) = rCj (rCj h (t ^ 1)) t := by
          dsimp [rCj]; rw [sq, pow_one]; group
        rw [hc, ht1, ← hsh_step h 1]; dsimp [t, rCj]; group
      have ht4 : rCj h (t ^ 4) = sh h 4 := by
        have hinv_t : t ^ 4 = t⁻¹ := by
          apply mul_left_cancel (a := t)
          rw [← pow_succ', h5 t, mul_inv_cancel]
        have hinv_g : g ^ 4 = g⁻¹ := by
          apply mul_left_cancel (a := g)
          rw [← pow_succ', h5 g, mul_inv_cancel]
        rw [hinv_t]; dsimp [sh, t, rCj]; rw [hinv_g]
        calc (g * z)⁻¹⁻¹ * h * (g * z)⁻¹ = g * (z * h * z⁻¹) * g⁻¹ := by group
          _ = g * ((h * z) * z⁻¹) * g⁻¹ := by rw [(hcz0 h hh).eq]
          _ = g⁻¹⁻¹ * h * g⁻¹ := by group
      have ht3 : rCj h (t ^ 3) = rCj (sh h 3) w := by
        have hstep4 : rCj (rCj h (t ^ 4)) t⁻¹ = rCj h (t ^ 3) := by
          have ht5 : t ^ 4 * t⁻¹ = t ^ 3 := by
            rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ]; group
          dsimp [rCj]; rw [← ht5]; group
        have hg4 : g ^ 4 = g⁻¹ := by
          apply mul_left_cancel (a := g)
          rw [← pow_succ', h5 g, mul_inv_cancel]
        have hg3 : g ^ 3 = (g ^ 2)⁻¹ := by
          apply mul_left_cancel (a := g ^ 2)
          rw [← pow_add, h5 g, mul_inv_cancel]
        rw [← hstep4, ht4]; dsimp [w, sh, t, rCj]; rw [hg4, hg3, sq]; group
      rw [ht0, ht1, ht2, ht3, ht4] at hnorm_t
      have hmid : rCj (sh h 2) z * rCj (sh h 3) w = sh h 2 * sh h 3 := by
        have e1 := mul_right_cancel (hnorm_t.trans hnorm_g.symm)
        exact mul_left_cancel (a := sh h 0 * sh h 1) (by simpa only [mul_assoc] using e1)
      dsimp [w] at hmid
      rw [hsh_inv h 3]
      dsimp [rCm, rCj]
      have hmul := congrArg
        (fun p ↦ (sh h 2)⁻¹ * p * ((sh z 4)⁻¹⁻¹ * (sh h 3)⁻¹ * (sh z 4)⁻¹)) hmid
      simpa only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, mul_inv_cancel,
        inv_mul_cancel, mul_one, inv_inv] using hmul
    let w := (sh y₀ 4)⁻¹
    let d : G → G := fun h ↦ rCm (sh h 2) y₀
    have hd_eq : ∀ h ∈ H, d h = rCm (sh h⁻¹ 3) w :=
      norm_ident y₀ (fun h hh ↦ hz0 h hh) (fun h hh ↦ by simpa [sh, rCj] using hz1 h hh)
    have hd_mul1 : ∀ a ∈ H, ∀ b ∈ H, d (a * b) = rCj (d a) (sh b 2) * d b := by
      intro a _ b _; dsimp [d]; rw [hsh_mul, rCm_mul_left]
    have hd_mul2 : ∀ a ∈ H, ∀ b ∈ H, d (a * b) = rCj (d b) (sh a 3)⁻¹ * d a := by
      intro a ha b hb
      rw [hd_eq (a * b) (H.mul_mem ha hb), mul_inv_rev, hsh_mul, rCm_mul_left,
        ← hd_eq b hb, ← hd_eq a ha, hsh_inv]
    let D : Subgroup G := Subgroup.closure {u : G | ∃ h ∈ H, u = d h}
    have hd_mem : ∀ h ∈ H, d h ∈ D := fun h hh ↦ Subgroup.subset_closure ⟨h, hh, rfl⟩
    have hH2_norm : ∀ b ∈ H, ∀ u ∈ D, rCj u (sh b 2) ∈ D := by
      intro b hb u hu
      have hstep : ∀ c ∈ H, ∀ x, (∃ h ∈ H, x = d h) → rCj x (sh c 2) ∈ D := by
        rintro c hc _ ⟨h, hh, rfl⟩
        have eq1 := hd_mul1 h hh c hc
        rw [eq_mul_inv_of_mul_eq eq1.symm]
        exact D.mul_mem (hd_mem _ (H.mul_mem hh hc)) (D.inv_mem (hd_mem c hc))
      refine Subgroup.closure_induction
        (fun x hx ↦ hstep b hb x hx)
        (by simp [rCj])
        (fun x₁ x₂ _ _ ih1 ih2 ↦ by
          rw [show rCj (x₁ * x₂) (sh b 2) = rCj x₁ (sh b 2) * rCj x₂ (sh b 2) by
            dsimp [rCj]; group]
          exact D.mul_mem ih1 ih2)
        (fun x₁ _ ih1 ↦ by
          rw [show rCj x₁⁻¹ (sh b 2) = (rCj x₁ (sh b 2))⁻¹ by dsimp [rCj]; group]
          exact D.inv_mem ih1)
        hu
    have hH3_norm : ∀ a ∈ H, ∀ u ∈ D, rCj u (sh a 3) ∈ D := by
      intro a ha u hu
      have hstep : ∀ c ∈ H, ∀ x, (∃ h ∈ H, x = d h) → rCj x (sh c 3) ∈ D := by
        rintro c hc _ ⟨h, hh, rfl⟩
        have eq2 := hd_mul2 c⁻¹ (H.inv_mem hc) h hh
        rw [hsh_inv c 3, inv_inv] at eq2
        rw [eq_mul_inv_of_mul_eq eq2.symm]
        exact D.mul_mem (hd_mem _ (H.mul_mem (H.inv_mem hc) hh))
          (D.inv_mem (hd_mem c⁻¹ (H.inv_mem hc)))
      refine Subgroup.closure_induction
        (fun x hx ↦ hstep a ha x hx)
        (by simp [rCj])
        (fun x₁ x₂ _ _ ih1 ih2 ↦ by
          rw [show rCj (x₁ * x₂) (sh a 3) = rCj x₁ (sh a 3) * rCj x₂ (sh a 3) by
            dsimp [rCj]; group]
          exact D.mul_mem ih1 ih2)
        (fun x₁ _ ih1 ↦ by
          rw [show rCj x₁⁻¹ (sh a 3) = (rCj x₁ (sh a 3))⁻¹ by dsimp [rCj]; group]
          exact D.inv_mem ih1)
        hu
    let s := y₀⁻¹ * w
    have hs_comm_D : ∀ u ∈ D, Commute s u := by
      have hgen : ∀ h ∈ H, Commute s (d h) := by
        intro h hh
        have hinv_id := norm_ident y₀⁻¹ (fun k hk ↦ (hz0 k hk).inv_left)
          (fun k hk ↦ by simpa [sh, rCj] using (hz1 k hk).inv_left) h hh
        have hw_inv : (sh y₀⁻¹ 4)⁻¹ = w⁻¹ := by dsimp [w]; rw [hsh_inv]
        rw [hw_inv] at hinv_id
        have hcm_inv : ∀ p q : G, rCm p q⁻¹ = rCj (rCm p q)⁻¹ q⁻¹ := by
          intro p q; dsimp [rCm, rCj]; group
        rw [hcm_inv (sh h 2) y₀, hcm_inv (sh h⁻¹ 3) w, ← hd_eq h hh] at hinv_id
        have hcj_eq : y₀ * d h * y₀⁻¹ = w * d h * w⁻¹ := by
          dsimp [rCj] at hinv_id
          have hmul := congrArg (fun p ↦ p⁻¹) hinv_id
          have hl : (y₀⁻¹⁻¹ * (d h)⁻¹ * y₀⁻¹)⁻¹ = y₀ * d h * y₀⁻¹ := by group
          have hr : (w⁻¹⁻¹ * (d h)⁻¹ * w⁻¹)⁻¹ = w * d h * w⁻¹ := by group
          rwa [hl, hr] at hmul
        change (y₀⁻¹ * w) * d h = d h * (y₀⁻¹ * w)
        have hmul := congrArg (fun p ↦ y₀⁻¹ * p * w) hcj_eq
        simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using hmul.symm
      intro u hu
      refine Subgroup.closure_induction
        (fun _ ⟨h, hh, heq⟩ ↦ by subst heq; exact hgen h hh)
        (Commute.one_right s)
        (fun _ _ _ _ ih1 ih2 ↦ ih1.mul_right ih2)
        (fun _ _ ih ↦ ih.inv_right)
        hu
    have hs_eq : s = sh y₀ 1 * sh y₀ 2 * sh y₀ 3 := by
      have hnorm_y : sh y₀ 4 * y₀ * sh y₀ 1 * sh y₀ 2 * sh y₀ 3 = 1 := by
        have h0 : y₀ * sh y₀ 1 * sh y₀ 2 * sh y₀ 3 * sh y₀ 4 = 1 := by
          calc y₀ * sh y₀ 1 * sh y₀ 2 * sh y₀ 3 * sh y₀ 4
              = (y₀ * g⁻¹) ^ 5 * g ^ 5 := by
                dsimp [sh, rCj]; simp only [pow_succ, pow_zero, one_mul]; group
            _ = 1 := by rw [h5 (y₀ * g⁻¹), h5 g, one_mul]
        have h1 := congrArg (fun p ↦ sh y₀ 4 * p * (sh y₀ 4)⁻¹) h0
        simpa only [mul_assoc, mul_inv_cancel, mul_one, one_mul] using h1
      have hinv := eq_inv_of_mul_eq_one_right (a := sh y₀ 4 * y₀)
        (b := sh y₀ 1 * sh y₀ 2 * sh y₀ 3) (by simpa only [mul_assoc] using hnorm_y)
      dsimp [s, w]
      rw [← mul_inv_rev, hinv]
    have hy1_H2 : ∀ k ∈ H, Commute (sh y₀ 1) (sh k 2) := by
      intro k hk
      have hcz1 : Commute y₀ (sh k 1) := by simpa [sh, rCj] using hz1 k hk
      have hc := rCj_comm hcz1 g
      rwa [show rCj y₀ g = sh y₀ 1 by dsimp [sh]; rw [pow_one], hsh_step k 1] at hc
    have hy2_H2 : ∀ k ∈ H, Commute (sh y₀ 2) (sh k 2) :=
      fun k hk ↦ rCj_comm (hz0 k hk) (g ^ 2)
    let t_tr := g⁻¹ * sh y₀ 3
    have hadj_D : ∀ u ∈ D, ∀ v ∈ D, Commute u (t_tr⁻¹ * v * t_tr) := by
      have hgen_v : ∀ h ∈ H, ∀ u ∈ D, Commute u (rCj (d h) t_tr) := by
        intro h hh u hu
        have hh' : h⁻¹ ∈ H := H.inv_mem hh
        have htr_d : rCj (d h) t_tr = (rCm (sh h⁻¹ 2) (sh y₀ 3))⁻¹ := by
          rw [hd_eq h hh]
          have h1 : rCj (rCm (sh h⁻¹ 3) w) g⁻¹ = rCm (sh h⁻¹ 2) (sh y₀ 3)⁻¹ := by
            have hb1 : rCj (sh h⁻¹ 3) g⁻¹ = sh h⁻¹ 2 := hsh_back h⁻¹ 2
            have hb2 : rCj w g⁻¹ = (sh y₀ 3)⁻¹ := by
              dsimp [w]
              rw [show rCj (sh y₀ 4)⁻¹ g⁻¹ = (rCj (sh y₀ 4) g⁻¹)⁻¹ by dsimp [rCj]; group,
                hsh_back y₀ 3]
            calc rCj (rCm (sh h⁻¹ 3) w) g⁻¹
                = rCm (rCj (sh h⁻¹ 3) g⁻¹) (rCj w g⁻¹) := by dsimp [rCm, rCj]; group
              _ = rCm (sh h⁻¹ 2) (sh y₀ 3)⁻¹ := by rw [hb1, hb2]
          calc rCj (rCm (sh h⁻¹ 3) w) t_tr
              = rCj (rCj (rCm (sh h⁻¹ 3) w) g⁻¹) (sh y₀ 3) := by dsimp [t_tr, rCj]; group
            _ = rCj (rCm (sh h⁻¹ 2) (sh y₀ 3)⁻¹) (sh y₀ 3) := by rw [h1]
            _ = (rCm (sh h⁻¹ 2) (sh y₀ 3))⁻¹ := by dsimp [rCm, rCj]; group
        rw [htr_d]
        have hcm_eq : rCm (sh h⁻¹ 2) (sh y₀ 3) = rCm (sh h⁻¹ 2) s := by
          rw [hs_eq]
          have c1 := (hy1_H2 h⁻¹ hh').eq
          have c2 := (hy2_H2 h⁻¹ hh').eq
          have hcj_s : (sh h⁻¹ 2)⁻¹ * (sh y₀ 1 * sh y₀ 2 * sh y₀ 3) * sh h⁻¹ 2 =
              sh y₀ 1 * sh y₀ 2 * ((sh h⁻¹ 2)⁻¹ * sh y₀ 3 * sh h⁻¹ 2) := by
            calc (sh h⁻¹ 2)⁻¹ * (sh y₀ 1 * sh y₀ 2 * sh y₀ 3) * sh h⁻¹ 2
                = ((sh h⁻¹ 2)⁻¹ * (sh y₀ 1 * sh h⁻¹ 2)) *
                    ((sh h⁻¹ 2)⁻¹ * (sh y₀ 2 * sh h⁻¹ 2)) *
                    ((sh h⁻¹ 2)⁻¹ * sh y₀ 3 * sh h⁻¹ 2) := by group
              _ = ((sh h⁻¹ 2)⁻¹ * (sh h⁻¹ 2 * sh y₀ 1)) *
                    ((sh h⁻¹ 2)⁻¹ * (sh h⁻¹ 2 * sh y₀ 2)) *
                    ((sh h⁻¹ 2)⁻¹ * sh y₀ 3 * sh h⁻¹ 2) := by rw [c1, c2]
              _ = sh y₀ 1 * sh y₀ 2 * ((sh h⁻¹ 2)⁻¹ * sh y₀ 3 * sh h⁻¹ 2) := by group
          dsimp [rCm, rCj]
          symm
          calc (sh h⁻¹ 2)⁻¹ * ((sh y₀ 1 * sh y₀ 2 * sh y₀ 3)⁻¹ * sh h⁻¹ 2 *
                (sh y₀ 1 * sh y₀ 2 * sh y₀ 3))
              = ((sh h⁻¹ 2)⁻¹ * (sh y₀ 1 * sh y₀ 2 * sh y₀ 3) * sh h⁻¹ 2)⁻¹ *
                  (sh y₀ 1 * sh y₀ 2 * sh y₀ 3) := by group
            _ = (sh y₀ 1 * sh y₀ 2 * ((sh h⁻¹ 2)⁻¹ * sh y₀ 3 * sh h⁻¹ 2))⁻¹ *
                  (sh y₀ 1 * sh y₀ 2 * sh y₀ 3) := by rw [hcj_s]
            _ = (sh h⁻¹ 2)⁻¹ * ((sh y₀ 3)⁻¹ * sh h⁻¹ 2 * sh y₀ 3) := by group
        rw [hcm_eq]
        apply Commute.inv_right
        have hcm_def : rCm (sh h⁻¹ 2) s = (rCj s (sh h⁻¹ 2))⁻¹ * s := by dsimp [rCm, rCj]; group
        rw [hcm_def]
        have hcj_comm : Commute u (rCj s (sh h⁻¹ 2)) := by
          have hu' : rCj u (sh h 2) ∈ D := hH2_norm h hh u hu
          have hc' := (hs_comm_D _ hu').symm
          have hconj := rCj_comm hc' (sh h⁻¹ 2)
          have hcancel : rCj (rCj u (sh h 2)) (sh h⁻¹ 2) = u := by
            rw [hsh_inv]; dsimp [rCj]; group
          rwa [hcancel] at hconj
        exact hcj_comm.inv_right.mul_right (hs_comm_D u hu).symm
      intro u hu v hv
      refine Subgroup.closure_induction
        (fun _ ⟨h, hh, heq⟩ ↦ by subst heq; exact hgen_v h hh u hu)
        (by rw [mul_one, inv_mul_cancel]; exact Commute.one_right u)
        (fun x₁ x₂ _ _ ih1 ih2 ↦ by
          rw [show t_tr⁻¹ * (x₁ * x₂) * t_tr = (t_tr⁻¹ * x₁ * t_tr) * (t_tr⁻¹ * x₂ * t_tr) by
            group]
          exact ih1.mul_right ih2)
        (fun x₁ _ ih1 ↦ by
          rw [show t_tr⁻¹ * x₁⁻¹ * t_tr = (t_tr⁻¹ * x₁ * t_tr)⁻¹ by group]
          exact ih1.inv_right)
        hv
    have h2engel : ∀ x y : ↥D, Commute x ⁅x, y⁆ := fun x y ↦
      Subtype.ext (commuting_translate_two_engel h5 D t_tr hadj_D x.1 x.2 y.1 y.2)
    have h5D : IsExponentFive ↥D := fun x ↦ Subtype.ext (h5 x.1)
    have hclass2 : ∀ x y z : ↥D, ⁅⁅x, y⁆, z⁆ = 1 :=
      two_engel_class_two_of_exp_five h5D h2engel
    let D' : Subgroup ↥D := ⁅(⊤ : Subgroup ↥D), ⊤⁆
    have _ : D'.Normal := inferInstance
    let Q := ↥D ⧸ D'
    have hQ_comm : IsMulCommutative Q :=
      isMulCommutative_iff.mpr fun p q ↦ by
        obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective D' p
        obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective D' q
        apply eq_of_div_eq_one
        have hdiv : QuotientGroup.mk' D' a * QuotientGroup.mk' D' b /
            (QuotientGroup.mk' D' b * QuotientGroup.mk' D' a) =
            QuotientGroup.mk' D' ⁅a, b⁆ := by
          simp only [commutatorElement_def, div_eq_mul_inv, map_mul, map_inv]; group
        rw [hdiv, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        exact Subgroup.commutator_mem_commutator trivial trivial
    let _ : CommGroup Q :=
      Group.commGroupOfCenterEqTop (Subgroup.center_eq_top_iff.mpr hQ_comm)
    let V := Additive Q
    have h5V : ∀ v : V, (5 : ℕ) • v = 0 := by
      intro v
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective D' (Additive.toMul v)
      change Additive.ofMul ((QuotientGroup.mk' D' x) ^ 5) = Additive.ofMul 1
      rw [← map_pow, h5D x, map_one]
    let mkHomD : ∀ (g₀ : G) (h1 : ∀ u ∈ D, g₀ * u * g₀⁻¹ ∈ D), V →+ V := fun g₀ h1 ↦
      let φ : ↥D →* ↥D :=
        { toFun := fun u ↦ ⟨g₀ * u.1 * g₀⁻¹, h1 u.1 u.2⟩
          map_one' := Subtype.ext (by dsimp; group)
          map_mul' := fun u₁ u₂ ↦ Subtype.ext (by
            change g₀ * (u₁.1 * u₂.1) * g₀⁻¹ = (g₀ * u₁.1 * g₀⁻¹) * (g₀ * u₂.1 * g₀⁻¹); group) }
      have hφ_D' : ∀ u ∈ D', φ u ∈ D' := by
        intro u hu
        dsimp only [D'] at hu ⊢
        rw [Subgroup.commutator_def] at hu ⊢
        refine Subgroup.closure_induction
          (fun _ ⟨a, _, b, _, heq⟩ ↦ by
            subst heq; rw [map_commutatorElement]
            exact Subgroup.subset_closure ⟨φ a, trivial, φ b, trivial, rfl⟩)
          (by rw [map_one]; exact Subgroup.one_mem _)
          (fun a b _ _ iha ihb ↦ by rw [map_mul]; exact Subgroup.mul_mem _ iha ihb)
          (fun a _ iha ↦ by rw [map_inv]; exact Subgroup.inv_mem _ iha)
          hu
      let fQ : Q →* Q := QuotientGroup.map D' D' φ hφ_D'
      { toFun := fun v ↦ Additive.ofMul (fQ (Additive.toMul v))
        map_zero' := by
          change Additive.ofMul (fQ 1) = Additive.ofMul 1
          rw [map_one]
        map_add' := fun v₁ v₂ ↦ by
          change Additive.ofMul (fQ (Additive.toMul v₁ * Additive.toMul v₂)) = _
          rw [map_mul]; rfl }
    have hL2_norm : ∀ h ∈ H, ∀ u ∈ D, sh h 2 * u * (sh h 2)⁻¹ ∈ D := by
      intro h hh u hu
      have h1 := hH2_norm h⁻¹ (H.inv_mem hh) u hu
      rwa [hsh_inv, rCj, inv_inv] at h1
    have hL3_norm : ∀ h ∈ H, ∀ u ∈ D, sh h 3 * u * (sh h 3)⁻¹ ∈ D := by
      intro h hh u hu
      have h1 := hH3_norm h⁻¹ (H.inv_mem hh) u hu
      rwa [hsh_inv, rCj, inv_inv] at h1
    let ρA : ↥H → (V →+ V) := fun h ↦ mkHomD (sh h.1 2) (hL2_norm h.1 h.2)
    let ρB : ↥H → (V →+ V) := fun h ↦ mkHomD (sh h.1 3) (hL3_norm h.1 h.2)
    have hρA_one : ∀ v : V, ρA 1 v = v := by
      intro v
      obtain ⟨u, h_eq⟩ := QuotientGroup.mk'_surjective D' (Additive.toMul v)
      have hv_eq : v = Additive.ofMul (QuotientGroup.mk' D' u) := by rw [h_eq]; rfl
      rw [hv_eq]
      change Additive.ofMul (QuotientGroup.mk' D' ⟨sh 1 2 * u.1 * (sh 1 2)⁻¹, _⟩) = _
      have h1 : (⟨sh 1 2 * u.1 * (sh 1 2)⁻¹, hL2_norm 1 H.one_mem u.1 u.2⟩ : ↥D) = u :=
        Subtype.ext (by dsimp [sh, rCj]; group)
      rw [h1]
    have hρA_mul : ∀ h₁ h₂ : ↥H, ∀ v : V, ρA (h₁ * h₂) v = ρA h₁ (ρA h₂ v) := by
      intro h₁ h₂ v
      obtain ⟨u, h_eq⟩ := QuotientGroup.mk'_surjective D' (Additive.toMul v)
      have hv_eq : v = Additive.ofMul (QuotientGroup.mk' D' u) := by rw [h_eq]; rfl
      rw [hv_eq]
      change Additive.ofMul (QuotientGroup.mk' D' ⟨sh (h₁.1 * h₂.1) 2 * u.1 *
          (sh (h₁.1 * h₂.1) 2)⁻¹, _⟩) =
        Additive.ofMul (QuotientGroup.mk' D' ⟨sh h₁.1 2 * (sh h₂.1 2 * u.1 * (sh h₂.1 2)⁻¹) *
          (sh h₁.1 2)⁻¹, _⟩)
      congr 2; apply Subtype.ext
      change sh (h₁.1 * h₂.1) 2 * u.1 * (sh (h₁.1 * h₂.1) 2)⁻¹ =
        sh h₁.1 2 * (sh h₂.1 2 * u.1 * (sh h₂.1 2)⁻¹) * (sh h₁.1 2)⁻¹
      rw [hsh_mul]; group
    have hρB_one : ∀ v : V, ρB 1 v = v := by
      intro v
      obtain ⟨u, h_eq⟩ := QuotientGroup.mk'_surjective D' (Additive.toMul v)
      have hv_eq : v = Additive.ofMul (QuotientGroup.mk' D' u) := by rw [h_eq]; rfl
      rw [hv_eq]
      change Additive.ofMul (QuotientGroup.mk' D' ⟨sh 1 3 * u.1 * (sh 1 3)⁻¹, _⟩) = _
      have h1 : (⟨sh 1 3 * u.1 * (sh 1 3)⁻¹, hL3_norm 1 H.one_mem u.1 u.2⟩ : ↥D) = u :=
        Subtype.ext (by dsimp [sh, rCj]; group)
      rw [h1]
    have hρB_mul : ∀ h₁ h₂ : ↥H, ∀ v : V, ρB (h₁ * h₂) v = ρB h₁ (ρB h₂ v) := by
      intro h₁ h₂ v
      obtain ⟨u, h_eq⟩ := QuotientGroup.mk'_surjective D' (Additive.toMul v)
      have hv_eq : v = Additive.ofMul (QuotientGroup.mk' D' u) := by rw [h_eq]; rfl
      rw [hv_eq]
      change Additive.ofMul (QuotientGroup.mk' D' ⟨sh (h₁.1 * h₂.1) 3 * u.1 *
          (sh (h₁.1 * h₂.1) 3)⁻¹, _⟩) =
        Additive.ofMul (QuotientGroup.mk' D' ⟨sh h₁.1 3 * (sh h₂.1 3 * u.1 * (sh h₂.1 3)⁻¹) *
          (sh h₁.1 3)⁻¹, _⟩)
      congr 2; apply Subtype.ext
      change sh (h₁.1 * h₂.1) 3 * u.1 * (sh (h₁.1 * h₂.1) 3)⁻¹ =
        sh h₁.1 3 * (sh h₂.1 3 * u.1 * (sh h₂.1 3)⁻¹) * (sh h₁.1 3)⁻¹
      rw [hsh_mul]; group
    let e : ↥H → V := fun h ↦ Additive.ofMul (QuotientGroup.mk' D' ⟨d h.1, hd_mem h.1 h.2⟩)
    have he_span : AddSubgroup.closure (Set.range e) = ⊤ := by
      apply top_unique
      intro v _
      obtain ⟨u, h_eq⟩ := QuotientGroup.mk'_surjective D' (Additive.toMul v)
      have hv_eq : v = Additive.ofMul (QuotientGroup.mk' D' u) := by rw [h_eq]; rfl
      rw [hv_eq]
      rcases u with ⟨x, hx⟩
      refine Subgroup.closure_induction
        (fun _ ⟨h, hh, heq⟩ ↦ by subst heq; exact AddSubgroup.subset_closure ⟨⟨h, hh⟩, rfl⟩)
        (by change (0 : V) ∈ _; exact AddSubgroup.zero_mem _)
        (fun a b ha hb iha ihb ↦ by
          change Additive.ofMul (QuotientGroup.mk' D' ⟨a, ha⟩) +
            Additive.ofMul (QuotientGroup.mk' D' ⟨b, hb⟩) ∈ _
          exact AddSubgroup.add_mem _ iha ihb)
        (fun a ha iha ↦ by
          change -Additive.ofMul (QuotientGroup.mk' D' ⟨a, ha⟩) ∈ _
          exact AddSubgroup.neg_mem _ iha)
        hx
    have he_mulA : ∀ h k : ↥H, e (h * k) = ρA k⁻¹ (e h) + e k := by
      intro h k
      change Additive.ofMul (QuotientGroup.mk' D' ⟨d (h.1 * k.1), _⟩) =
        Additive.ofMul (QuotientGroup.mk' D' ⟨sh k.1⁻¹ 2 * d h.1 * (sh k.1⁻¹ 2)⁻¹, _⟩ *
          QuotientGroup.mk' D' ⟨d k.1, _⟩)
      rw [← map_mul]
      congr 2; apply Subtype.ext
      change d (h.1 * k.1) = sh k.1⁻¹ 2 * d h.1 * (sh k.1⁻¹ 2)⁻¹ * d k.1
      rw [hd_mul1 h.1 h.2 k.1 k.2, hsh_inv]; dsimp [rCj]; group
    have he_mulB : ∀ h k : ↥H, e (h * k) = ρB h (e k) + e h := by
      intro h k
      change Additive.ofMul (QuotientGroup.mk' D' ⟨d (h.1 * k.1), _⟩) =
        Additive.ofMul (QuotientGroup.mk' D' ⟨sh h.1 3 * d k.1 * (sh h.1 3)⁻¹, _⟩ *
          QuotientGroup.mk' D' ⟨d h.1, _⟩)
      rw [← map_mul]
      congr 2; apply Subtype.ext
      change d (h.1 * k.1) = sh h.1 3 * d k.1 * (sh h.1 3)⁻¹ * d h.1
      rw [hd_mul2 h.1 h.2 k.1 k.2]; dsimp [rCj]; group
    have hρAB_comm : ∀ (l h : ↥H) (v : V), ρA l (ρB h v) = ρB h (ρA l v) := by
      intro l h
      have hon_e : ∀ k : ↥H, ρA l (ρB h (e k)) = ρB h (ρA l (e k)) := by
        intro k
        have hassoc : e ((h * k) * l⁻¹) = e (h * (k * l⁻¹)) := by rw [mul_assoc]
        rw [he_mulA (h * k) l⁻¹, inv_inv, he_mulB h k, map_add,
          he_mulB h (k * l⁻¹), he_mulA k l⁻¹, inv_inv, map_add] at hassoc
        have hhl : ρA l (e h) + e l⁻¹ = ρB h (e l⁻¹) + e h := by
          have e1 := he_mulA h l⁻¹
          rw [inv_inv] at e1
          rw [← e1, he_mulB h l⁻¹]
        calc ρA l (ρB h (e k))
            = (ρA l (ρB h (e k)) + ρA l (e h) + e l⁻¹) - (ρA l (e h) + e l⁻¹) := by abel
          _ = (ρB h (ρA l (e k)) + (ρB h (e l⁻¹) + e h)) - (ρB h (e l⁻¹) + e h) := by
              rw [← add_assoc (ρB h (ρA l (e k))), ← hassoc, hhl]
          _ = ρB h (ρA l (e k)) := by abel
      intro v
      have hv_top : v ∈ AddSubgroup.closure (Set.range e) := by rw [he_span]; trivial
      refine AddSubgroup.closure_induction
        (fun _ ⟨k, heq⟩ ↦ by subst heq; exact hon_e k)
        (by simp)
        (fun x y _ _ ihx ihy ↦ by rw [map_add, map_add, map_add, map_add, ihx, ihy])
        (fun x _ ihx ↦ by rw [map_neg, map_neg, map_neg, map_neg, ihx])
        hv_top
    have hρA_five : ∀ (l : ↥H) (v : V), ρA l (ρA l (ρA l (ρA l (ρA l v)))) = v := by
      intro l v
      have hp : ρA (l ^ 5) v = v := by
        rw [show l ^ 5 = 1 from Subtype.ext (h5 l.1), hρA_one]
      simpa only [pow_succ, pow_zero, hρA_mul, hρA_one] using hp
    have hρB_five : ∀ (h : ↥H) (v : V), ρB h (ρB h (ρB h (ρB h (ρB h v)))) = v := by
      intro h v
      have hp : ρB (h ^ 5) v = v := by
        rw [show h ^ 5 = 1 from Subtype.ext (h5 h.1), hρB_one]
      simpa only [pow_succ, pow_zero, hρB_mul, hρB_one] using hp
    have hρAB_norm : ∀ (l h : ↥H) (i j : Fin 5) (v : V),
        addNormFive ((homIter (ρA l) i.1).comp (homIter (ρB h) j.1)) v = 0 := by
      intro l h i j v
      let q : G := (sh l.1 2) ^ i.1 * (sh h.1 3) ^ j.1
      have hA_it : ∀ (n : ℕ) (u : ↥D),
          homIter (ρA l) n (Additive.ofMul (QuotientGroup.mk' D' u)) =
            Additive.ofMul (QuotientGroup.mk' D'
              ⟨(sh l.1 2) ^ n * u.1 * ((sh l.1 2) ^ n)⁻¹, by
                have hp : sh (l.1 ^ n) 2 = (sh l.1 2) ^ n := by
                  induction n with
                  | zero => simp [sh, rCj]
                  | succ m ihm => rw [pow_succ, pow_succ, hsh_mul, ihm]
                rw [← hp]; exact hL2_norm _ (H.pow_mem l.2 n) u.1 u.2⟩) := by
        intro n
        induction n with
        | zero =>
          intro u
          change Additive.ofMul (QuotientGroup.mk' D' u) = _
          congr 1; congr 1; apply Subtype.ext; simp
        | succ m ihm =>
          intro u
          rw [homIter_succ, ihm u]
          change Additive.ofMul (QuotientGroup.mk' D'
              ⟨sh l.1 2 * ((sh l.1 2) ^ m * u.1 * ((sh l.1 2) ^ m)⁻¹) * (sh l.1 2)⁻¹, _⟩) = _
          congr 1; congr 1; apply Subtype.ext
          change sh l.1 2 * ((sh l.1 2) ^ m * u.1 * ((sh l.1 2) ^ m)⁻¹) * (sh l.1 2)⁻¹ =
            (sh l.1 2) ^ (m + 1) * u.1 * ((sh l.1 2) ^ (m + 1))⁻¹
          rw [pow_succ']; group
      have hB_it : ∀ (n : ℕ) (u : ↥D),
          homIter (ρB h) n (Additive.ofMul (QuotientGroup.mk' D' u)) =
            Additive.ofMul (QuotientGroup.mk' D'
              ⟨(sh h.1 3) ^ n * u.1 * ((sh h.1 3) ^ n)⁻¹, by
                have hp : sh (h.1 ^ n) 3 = (sh h.1 3) ^ n := by
                  induction n with
                  | zero => simp [sh, rCj]
                  | succ m ihm => rw [pow_succ, pow_succ, hsh_mul, ihm]
                rw [← hp]; exact hL3_norm _ (H.pow_mem h.2 n) u.1 u.2⟩) := by
        intro n
        induction n with
        | zero =>
          intro u
          change Additive.ofMul (QuotientGroup.mk' D' u) = _
          congr 1; congr 1; apply Subtype.ext; simp
        | succ m ihm =>
          intro u
          rw [homIter_succ, ihm u]
          change Additive.ofMul (QuotientGroup.mk' D'
              ⟨sh h.1 3 * ((sh h.1 3) ^ m * u.1 * ((sh h.1 3) ^ m)⁻¹) * (sh h.1 3)⁻¹, _⟩) = _
          congr 1; congr 1; apply Subtype.ext
          change sh h.1 3 * ((sh h.1 3) ^ m * u.1 * ((sh h.1 3) ^ m)⁻¹) * (sh h.1 3)⁻¹ =
            (sh h.1 3) ^ (m + 1) * u.1 * ((sh h.1 3) ^ (m + 1))⁻¹
          rw [pow_succ']; group
      have hq_normD : ∀ (m : ℕ) (u : G), u ∈ D → q ^ m * u * (q ^ m)⁻¹ ∈ D := by
        intro m
        induction m with
        | zero => intro u hu; simpa using hu
        | succ m ihm =>
          intro u hu
          rw [pow_succ', show (q * q ^ m) * u * (q * q ^ m)⁻¹ =
            q * (q ^ m * u * (q ^ m)⁻¹) * q⁻¹ by group]
          dsimp [q]
          rw [show ((sh l.1 2) ^ i.1 * (sh h.1 3) ^ j.1) * (q ^ m * u * (q ^ m)⁻¹) *
              ((sh l.1 2) ^ i.1 * (sh h.1 3) ^ j.1)⁻¹ =
              (sh l.1 2) ^ i.1 * ((sh h.1 3) ^ j.1 * (q ^ m * u * (q ^ m)⁻¹) *
                ((sh h.1 3) ^ j.1)⁻¹) * ((sh l.1 2) ^ i.1)⁻¹ by group]
          have hp2 : sh (l.1 ^ i.1) 2 = (sh l.1 2) ^ i.1 := by
            induction i.1 with
            | zero => simp [sh, rCj]
            | succ r ihr => rw [pow_succ, pow_succ, hsh_mul, ihr]
          have hp3 : sh (h.1 ^ j.1) 3 = (sh h.1 3) ^ j.1 := by
            induction j.1 with
            | zero => simp [sh, rCj]
            | succ r ihr => rw [pow_succ, pow_succ, hsh_mul, ihr]
          rw [← hp2, ← hp3]
          exact hL2_norm _ (H.pow_mem l.2 i.1) _
            (hL3_norm _ (H.pow_mem h.2 j.1) _ (ihm u hu))
      let γ := (homIter (ρA l) i.1).comp (homIter (ρB h) j.1)
      obtain ⟨u, h_eq⟩ := QuotientGroup.mk'_surjective D' (Additive.toMul v)
      have hv_eq : v = Additive.ofMul (QuotientGroup.mk' D' u) := by rw [h_eq]; rfl
      rw [hv_eq]
      have hγ_pow : ∀ (m : ℕ),
          homIter γ m (Additive.ofMul (QuotientGroup.mk' D' u)) =
            Additive.ofMul
              (QuotientGroup.mk' D' ⟨q ^ m * u.1 * (q ^ m)⁻¹, hq_normD m u.1 u.2⟩) := by
        intro m
        induction m with
        | zero =>
          change Additive.ofMul (QuotientGroup.mk' D' u) = _
          congr 1; congr 1; apply Subtype.ext; simp
        | succ m ihm =>
          rw [homIter_succ, ihm, AddMonoidHom.comp_apply, hB_it j.1, hA_it i.1]
          congr 1; congr 1; apply Subtype.ext
          change (sh l.1 2) ^ i.1 * ((sh h.1 3) ^ j.1 * (q ^ m * u.1 * (q ^ m)⁻¹) *
              ((sh h.1 3) ^ j.1)⁻¹) * ((sh l.1 2) ^ i.1)⁻¹ = q ^ (m + 1) * u.1 * (q ^ (m + 1))⁻¹
          rw [pow_succ']
          have hq_def : (sh l.1 2) ^ i.1 * (sh h.1 3) ^ j.1 = q := rfl
          calc (sh l.1 2) ^ i.1 * ((sh h.1 3) ^ j.1 * (q ^ m * u.1 * (q ^ m)⁻¹) *
                ((sh h.1 3) ^ j.1)⁻¹) * ((sh l.1 2) ^ i.1)⁻¹
              = ((sh l.1 2) ^ i.1 * (sh h.1 3) ^ j.1) * (q ^ m * u.1 * (q ^ m)⁻¹) *
                  ((sh l.1 2) ^ i.1 * (sh h.1 3) ^ j.1)⁻¹ := by group
            _ = q * (q ^ m * u.1 * (q ^ m)⁻¹) * q⁻¹ := by rw [hq_def]
            _ = (q * q ^ m) * u.1 * (q * q ^ m)⁻¹ := by group
      change Additive.ofMul (QuotientGroup.mk' D' u *
        Additive.toMul (homIter γ 1 (Additive.ofMul (QuotientGroup.mk' D' u))) *
        Additive.toMul (homIter γ 2 (Additive.ofMul (QuotientGroup.mk' D' u))) *
        Additive.toMul (homIter γ 3 (Additive.ofMul (QuotientGroup.mk' D' u))) *
        Additive.toMul (homIter γ 4 (Additive.ofMul (QuotientGroup.mk' D' u)))) = 0
      rw [hγ_pow 1, hγ_pow 2, hγ_pow 3, hγ_pow 4]
      change Additive.ofMul (QuotientGroup.mk' D' u *
        QuotientGroup.mk' D' ⟨q ^ 1 * u.1 * (q ^ 1)⁻¹, _⟩ *
        QuotientGroup.mk' D' ⟨q ^ 2 * u.1 * (q ^ 2)⁻¹, _⟩ *
        QuotientGroup.mk' D' ⟨q ^ 3 * u.1 * (q ^ 3)⁻¹, _⟩ *
        QuotientGroup.mk' D' ⟨q ^ 4 * u.1 * (q ^ 4)⁻¹, _⟩) = Additive.ofMul 1
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
      congr 1
      suffices hprod_one : (u * ⟨q ^ 1 * u.1 * (q ^ 1)⁻¹, hq_normD 1 u.1 u.2⟩ *
          ⟨q ^ 2 * u.1 * (q ^ 2)⁻¹, hq_normD 2 u.1 u.2⟩ *
          ⟨q ^ 3 * u.1 * (q ^ 3)⁻¹, hq_normD 3 u.1 u.2⟩ *
          ⟨q ^ 4 * u.1 * (q ^ 4)⁻¹, hq_normD 4 u.1 u.2⟩ : ↥D) = 1 by
        rw [hprod_one, map_one]
      apply Subtype.ext
      change u.1 * (q ^ 1 * u.1 * (q ^ 1)⁻¹) * (q ^ 2 * u.1 * (q ^ 2)⁻¹) *
        (q ^ 3 * u.1 * (q ^ 3)⁻¹) * (q ^ 4 * u.1 * (q ^ 4)⁻¹) = 1
      calc u.1 * (q ^ 1 * u.1 * (q ^ 1)⁻¹) * (q ^ 2 * u.1 * (q ^ 2)⁻¹) *
            (q ^ 3 * u.1 * (q ^ 3)⁻¹) * (q ^ 4 * u.1 * (q ^ 4)⁻¹)
          = (u.1 * q) ^ 5 * (q ^ 5)⁻¹ := by
            simp only [pow_succ, pow_zero, one_mul]; group
        _ = 1 := by rw [h5 (u.1 * q), h5 q, inv_one, mul_one]
    have hH_sub_perf : ⁅(⊤ : Subgroup ↥H), (⊤ : Subgroup ↥H)⁆ = ⊤ := by
      have hmap_top : (⊤ : Subgroup ↥H).map H.subtype = H := by ext x; simp
      apply Subgroup.map_subtype_inj.mp
      rw [Subgroup.map_commutator, hmap_top, hH]
    let IA := AddSubgroup.closure {t : V | ∃ (l : ↥H) (v : V), t = ρA l v - v}
    have hIA_top : IA = ⊤ := by
      let πA : V →+ (V ⧸ IA) := QuotientAddGroup.mk' IA
      let fA : ↥H →* Multiplicative (V ⧸ IA) :=
        { toFun := fun h ↦ Multiplicative.ofAdd (πA (e h))
          map_one' := by
            have he1 : e 1 = 0 := by
              have h1 := he_mulA 1 1
              rw [mul_one, inv_one, hρA_one] at h1
              calc e 1 = (e 1 + e 1) - e 1 := by abel
                _ = e 1 - e 1 := by rw [← h1]
                _ = 0 := by abel
            change Multiplicative.ofAdd (πA (e 1)) = 1
            rw [he1, map_zero]; rfl
          map_mul' := fun h k ↦ by
            change Multiplicative.ofAdd (πA (e (h * k))) =
              Multiplicative.ofAdd (πA (e h) + πA (e k))
            congr 1
            rw [he_mulA h k, map_add]
            have hdiff : πA (ρA k⁻¹ (e h) - e h) = 0 :=
              (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure ⟨k⁻¹, e h, rfl⟩)
            rw [map_sub] at hdiff
            rw [sub_eq_zero.mp hdiff] }
      have hfA_triv : ∀ h : ↥H, πA (e h) = 0 := by
        intro h
        have htop : h ∈ (⊤ : Subgroup ↥H) := trivial
        rw [← hH_sub_perf, Subgroup.commutator_def] at htop
        suffices hm : fA h = 1 from Multiplicative.ofAdd.injective hm
        refine Subgroup.closure_induction
          (fun _ ⟨a, _, b, _, heq⟩ ↦ by
            subst heq
            rw [map_commutatorElement, commutatorElement_def]
            change Multiplicative.ofAdd (πA (e a) + πA (e b) + -πA (e a) + -πA (e b)) =
              Multiplicative.ofAdd 0
            congr 1; abel)
          (map_one fA)
          (fun a b _ _ iha ihb ↦ by rw [map_mul, iha, ihb, one_mul])
          (fun a _ iha ↦ by rw [map_inv, iha, inv_one])
          htop
      apply top_unique
      rw [← he_span, AddSubgroup.closure_le]
      rintro _ ⟨h, rfl⟩
      exact (QuotientAddGroup.eq_zero_iff _).mp (hfA_triv h)
    let IB := AddSubgroup.closure {t : V | ∃ (h : ↥H) (v : V), t = ρB h v - v}
    have hIB_top : IB = ⊤ := by
      let πB : V →+ (V ⧸ IB) := QuotientAddGroup.mk' IB
      let fB : ↥H →* Multiplicative (V ⧸ IB) :=
        { toFun := fun h ↦ Multiplicative.ofAdd (πB (e h))
          map_one' := by
            have he1 : e 1 = 0 := by
              have h1 := he_mulB 1 1
              rw [mul_one, hρB_one] at h1
              calc e 1 = (e 1 + e 1) - e 1 := by abel
                _ = e 1 - e 1 := by rw [← h1]
                _ = 0 := by abel
            change Multiplicative.ofAdd (πB (e 1)) = 1
            rw [he1, map_zero]; rfl
          map_mul' := fun h k ↦ by
            change Multiplicative.ofAdd (πB (e (h * k))) =
              Multiplicative.ofAdd (πB (e h) + πB (e k))
            congr 1
            rw [he_mulB h k, map_add]
            have hdiff : πB (ρB h (e k) - e k) = 0 :=
              (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure ⟨h, e k, rfl⟩)
            rw [map_sub] at hdiff
            rw [sub_eq_zero.mp hdiff, add_comm] }
      have hfB_triv : ∀ h : ↥H, πB (e h) = 0 := by
        intro h
        have htop : h ∈ (⊤ : Subgroup ↥H) := trivial
        rw [← hH_sub_perf, Subgroup.commutator_def] at htop
        suffices hm : fB h = 1 from Multiplicative.ofAdd.injective hm
        refine Subgroup.closure_induction
          (fun _ ⟨a, _, b, _, heq⟩ ↦ by
            subst heq
            rw [map_commutatorElement, commutatorElement_def]
            change Multiplicative.ofAdd (πB (e a) + πB (e b) + -πB (e a) + -πB (e b)) =
              Multiplicative.ofAdd 0
            congr 1; abel)
          (map_one fB)
          (fun a b _ _ iha ihb ↦ by rw [map_mul, iha, ihb, one_mul])
          (fun a _ iha ↦ by rw [map_inv, iha, inv_one])
          htop
      apply top_unique
      rw [← he_span, AddSubgroup.closure_le]
      rintro _ ⟨h, rfl⟩
      exact (QuotientAddGroup.eq_zero_iff _).mp (hfB_triv h)
    have hsqA_top : sqDiffSpan ρA = ⊤ :=
      exponent_five_diff_span_eq_sq_diff_span h5V ρA hρA_one hρA_mul hIA_top
    have hsqB_top : sqDiffSpan ρB = ⊤ :=
      exponent_five_diff_span_eq_sq_diff_span h5V ρB hρB_one hρB_mul hIB_top
    have hsqB_zero : ∀ (h : ↥H) (v : V), addSqDiff (ρB h) v = 0 := by
      intro h v
      have hv_in : v ∈ sqDiffSpan ρA := by rw [hsqA_top]; trivial
      refine AddSubgroup.closure_induction
        (fun _ ⟨l, z, heq⟩ ↦ by
          subst heq
          exact exponent_five_mixed_norm_sq_mul_sq h5V (ρB h) (ρA l)
            (fun t ↦ (hρAB_comm l h t).symm) (hρB_five h) (hρA_five l)
            (fun i j t ↦ by
              have hcomm_ij : ((homIter (ρB h) i.1).comp (homIter (ρA l) j.1)) =
                  ((homIter (ρA l) j.1).comp (homIter (ρB h) i.1)) :=
                AddMonoidHom.ext fun x ↦ (homIter_comm (ρA l) (ρB h) (hρAB_comm l h) j.1 i.1 x).symm
              rw [hcomm_ij]
              exact hρAB_norm l h j i t)
            z)
        (map_zero _)
        (fun p q _ _ ihp ihq ↦ by rw [map_add, ihp, ihq, add_zero])
        (fun p _ ihp ↦ by rw [map_neg, ihp, neg_zero])
        hv_in
    have hV_triv : ∀ v : V, v = 0 := by
      intro v
      have hv_in : v ∈ sqDiffSpan ρB := by rw [hsqB_top]; trivial
      refine AddSubgroup.closure_induction
        (fun _ ⟨h, z, heq⟩ ↦ by subst heq; exact hsqB_zero h z)
        rfl
        (fun p q _ _ ihp ihq ↦ by rw [ihp, ihq, add_zero])
        (fun p _ ihp ↦ by rw [ihp, neg_zero])
        hv_in
    have hD_le_D' : ∀ u : ↥D, u ∈ D' := by
      intro u
      have h1 : QuotientGroup.mk' D' u = 1 :=
        Additive.ofMul.injective (hV_triv (Additive.ofMul (QuotientGroup.mk' D' u)))
      exact (QuotientGroup.eq_one_iff u).mp h1
    have hD_comm : ∀ x y : ↥D, ⁅x, y⁆ = 1 := by
      intro x y
      have hx' : x ∈ D' := hD_le_D' x
      dsimp only [D'] at hx'
      rw [Subgroup.commutator_def] at hx'
      refine Subgroup.closure_induction
        (fun _ ⟨a, _, b, _, heq⟩ ↦ by subst heq; exact hclass2 a b y)
        (by simp [commutatorElement_def])
        (fun a b _ _ iha ihb ↦ by
          have hm : ⁅a * b, y⁆ = (a * ⁅b, y⁆ * a⁻¹) * ⁅a, y⁆ := by
            simp only [commutatorElement_def]; group
          rw [hm, ihb, iha]; group)
        (fun a _ iha ↦ by
          have hi : ⁅a⁻¹, y⁆ = a⁻¹ * ⁅a, y⁆⁻¹ * a := by
            simp only [commutatorElement_def]; group
          rw [hi, iha]; group)
        hx'
    have hD'_bot : D' = ⊥ := by
      dsimp only [D']
      rw [eq_bot_iff, Subgroup.commutator_def, Subgroup.closure_le]
      rintro _ ⟨a, _, b, _, rfl⟩
      exact Subgroup.mem_bot.mpr (hD_comm a b)
    intro h hh
    have hd_one : (⟨d h, hd_mem h hh⟩ : ↥D) = 1 := by
      have hm := hD_le_D' ⟨d h, hd_mem h hh⟩
      rwa [hD'_bot, Subgroup.mem_bot] at hm
    exact (rCm_one_iff.mp (congrArg Subtype.val hd_one)).symm
  have hall : ∀ (k : ℕ), (∀ h ∈ H, Commute y ((g ^ k)⁻¹ * h * g ^ k)) ∧
      (∀ h ∈ H, Commute y ((g ^ (k + 1))⁻¹ * h * g ^ (k + 1))) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun h hh ↦ by simpa using hy0 h hh, fun h hh ↦ by simpa using hy1 h hh⟩
    | succ m ihm =>
      refine ⟨ihm.2, ?_⟩
      let gm := g ^ m
      have hz0' : ∀ h ∈ H, Commute (gm * y * gm⁻¹) h := by
        intro h hh
        have hc := (ihm.1 h hh).eq
        change (gm * y * gm⁻¹) * h = h * (gm * y * gm⁻¹)
        dsimp [gm]
        calc (g ^ m * y * (g ^ m)⁻¹) * h
            = g ^ m * (y * ((g ^ m)⁻¹ * h * g ^ m)) * (g ^ m)⁻¹ := by group
          _ = g ^ m * (((g ^ m)⁻¹ * h * g ^ m) * y) * (g ^ m)⁻¹ := by rw [hc]
          _ = h * (g ^ m * y * (g ^ m)⁻¹) := by group
      have hz1' : ∀ h ∈ H, Commute (gm * y * gm⁻¹) (g⁻¹ * h * g) := by
        intro h hh
        have hc := (ihm.2 h hh).eq
        rw [pow_succ] at hc
        change (gm * y * gm⁻¹) * (g⁻¹ * h * g) = (g⁻¹ * h * g) * (gm * y * gm⁻¹)
        dsimp [gm]
        calc (g ^ m * y * (g ^ m)⁻¹) * (g⁻¹ * h * g)
            = g ^ m * (y * ((g ^ m * g)⁻¹ * h * (g ^ m * g))) * (g ^ m)⁻¹ := by group
          _ = g ^ m * (((g ^ m * g)⁻¹ * h * (g ^ m * g)) * y) * (g ^ m)⁻¹ := by rw [hc]
          _ = (g⁻¹ * h * g) * (g ^ m * y * (g ^ m)⁻¹) := by group
      have hz2' := step2 (gm * y * gm⁻¹) hz0' hz1'
      intro h hh
      have hc := (hz2' h hh).eq
      change y * ((g ^ (m + 2))⁻¹ * h * g ^ (m + 2)) =
        ((g ^ (m + 2))⁻¹ * h * g ^ (m + 2)) * y
      rw [pow_add g m 2]
      dsimp [gm] at hc
      calc y * ((g ^ m * g ^ 2)⁻¹ * h * (g ^ m * g ^ 2))
          = (g ^ m)⁻¹ * ((g ^ m * y * (g ^ m)⁻¹) * ((g ^ 2)⁻¹ * h * g ^ 2)) * g ^ m := by group
        _ = (g ^ m)⁻¹ * (((g ^ 2)⁻¹ * h * g ^ 2) * (g ^ m * y * (g ^ m)⁻¹)) * g ^ m := by rw [hc]
        _ = ((g ^ m * g ^ 2)⁻¹ * h * (g ^ m * g ^ 2)) * y := by group
  exact fun k ↦ (hall k).1

/-- **Any Two Distinct Centralizations Force All Five** (`ConjugationTests.md` §2): In any group
`G` of exponent dividing `5`, if `H ≤ G` is perfect (`⁅H, H⁆ = H`) and `y : G` centralizes
`(g ^ i.1)⁻¹ H (g ^ i.1)` and `(g ^ j.1)⁻¹ H (g ^ j.1)` for two distinct residues `i ≠ j : Fin 5`,
then `y` centralizes `(g ^ k.1)⁻¹ H (g ^ k.1)` for every `k : Fin 5`. -/
theorem exponent_five_two_centralizations_all_five {G : Type*} [Group G] (h5 : IsExponentFive G)
    (H : Subgroup G) (hH : ⁅H, H⁆ = H) (g y : G) {i j : Fin 5} (hij : i ≠ j)
    (hyi : ∀ h ∈ H, Commute y ((g ^ i.1)⁻¹ * h * g ^ i.1))
    (hyj : ∀ h ∈ H, Commute y ((g ^ j.1)⁻¹ * h * g ^ j.1)) :
    ∀ (k : Fin 5), ∀ h ∈ H, Commute y ((g ^ k.1)⁻¹ * h * g ^ k.1) := by
  have hpow_mod : ∀ n : ℕ, g ^ (n % 5) = g ^ n := by
    intro n
    have hdiv : n = n % 5 + 5 * (n / 5) := (Nat.mod_add_div n 5).symm
    conv_rhs => rw [hdiv, pow_add, pow_mul, h5 g, one_pow, mul_one]
  let φ : G ≃* G := MulAut.conj ((g ^ i.1)⁻¹)
  have hφ_eval : ∀ h : G, φ h = (g ^ i.1)⁻¹ * h * g ^ i.1 := by
    intro h; change (g ^ i.1)⁻¹ * h * (g ^ i.1)⁻¹⁻¹ = _; rw [inv_inv]
  let Hi : Subgroup G := H.map φ.toMonoidHom
  have hHi_perf : ⁅Hi, Hi⁆ = Hi := by
    dsimp [Hi]; rw [← Subgroup.map_commutator, hH]
  let s : Fin 5 := j - i
  have hs0 : s ≠ 0 := sub_ne_zero.mpr hij.symm
  let gs : G := g ^ s.1
  have hz0 : ∀ u ∈ Hi, Commute y u := by
    rintro _ ⟨h, hh, rfl⟩
    change Commute y (φ h)
    rw [hφ_eval]
    exact hyi h hh
  have hz1 : ∀ u ∈ Hi, Commute y (gs⁻¹ * u * gs) := by
    rintro _ ⟨h, hh, rfl⟩
    change Commute y (gs⁻¹ * φ h * gs)
    rw [hφ_eval]
    have hmod : (i + s).1 = (i.1 + s.1) % 5 := rfl
    have his : i + s = j := add_sub_cancel i j
    have hg_eq : gs⁻¹ * ((g ^ i.1)⁻¹ * h * g ^ i.1) * gs = (g ^ j.1)⁻¹ * h * g ^ j.1 := by
      dsimp [gs]
      have hp : g ^ i.1 * g ^ s.1 = g ^ j.1 := by
        rw [← pow_add, ← hpow_mod (i.1 + s.1), ← hmod, his]
      calc (g ^ s.1)⁻¹ * ((g ^ i.1)⁻¹ * h * g ^ i.1) * g ^ s.1
          = (g ^ i.1 * g ^ s.1)⁻¹ * h * (g ^ i.1 * g ^ s.1) := by group
        _ = (g ^ j.1)⁻¹ * h * g ^ j.1 := by rw [hp]
    rw [hg_eq]
    exact hyj h hh
  have hall := exponent_five_two_centralizations_consec h5 Hi hHi_perf gs y hz0 hz1
  intro k h hh
  have hex_r : ∃ r : Fin 5, i + r * s = k := by
    have hfin : ∀ (a b c : Fin 5), b ≠ 0 → ∃ r : Fin 5, a + r * b = c := by decide
    exact hfin i s k hs0
  obtain ⟨r, hr⟩ := hex_r
  have hm := hall r.1 (φ h) (Subgroup.mem_map_of_mem φ.toMonoidHom hh)
  have hmod_all : ∀ a r' b : Fin 5, (a + r' * b).1 = (a.1 + b.1 * r'.1) % 5 := by decide
  have hg_eq : (gs ^ r.1)⁻¹ * (φ h) * gs ^ r.1 = (g ^ k.1)⁻¹ * h * g ^ k.1 := by
    rw [hφ_eval]; dsimp [gs]
    have hp : g ^ i.1 * (g ^ s.1) ^ r.1 = g ^ k.1 := by
      rw [← pow_mul, ← pow_add, ← hpow_mod (i.1 + s.1 * r.1), ← hmod_all i r s, hr]
    calc ((g ^ s.1) ^ r.1)⁻¹ * ((g ^ i.1)⁻¹ * h * g ^ i.1) * (g ^ s.1) ^ r.1
        = (g ^ i.1 * (g ^ s.1) ^ r.1)⁻¹ * h * (g ^ i.1 * (g ^ s.1) ^ r.1) := by group
      _ = (g ^ k.1)⁻¹ * h * g ^ k.1 := by rw [hp]
  rwa [hg_eq] at hm

/-- **Mal'cev `x v⁻¹ x` Closure of Perfect-Centralizing Conjugators** (`ConjugationTests.md` §2):
In any group `G` of exponent dividing `5`, for any perfect subgroup `H ≤ G` (`⁅H, H⁆ = H`) and
`y : G`, the set `{u : G | ∀ h ∈ H, Commute (u⁻¹ * y * u) h}` is closed under `x * v⁻¹ * x`. -/
theorem exponent_five_centralizer_conjugators_malcev_closed {G : Type*} [Group G]
    (h5 : IsExponentFive G) (H : Subgroup G) (hH : ⁅H, H⁆ = H) (y x v : G)
    (hx : ∀ h ∈ H, Commute (x⁻¹ * y * x) h)
    (hv : ∀ h ∈ H, Commute (v⁻¹ * y * v) h) :
    ∀ h ∈ H, Commute ((x * v⁻¹ * x)⁻¹ * y * (x * v⁻¹ * x)) h := by
  let y' := v⁻¹ * y * v
  let g' := x⁻¹ * v
  have hy'0 : ∀ h ∈ H, Commute y' h := hv
  have hy'1 : ∀ h ∈ H, Commute y' (g'⁻¹ * h * g') := by
    intro h hh
    have hc := rCj_comm (hx h hh) g'
    have h1 : rCj (x⁻¹ * y * x) g' = y' := by dsimp [y', g', rCj]; group
    rwa [h1] at hc
  have h2 := exponent_five_two_centralizations_consec h5 H hH g' y' hy'0 hy'1 2
  intro h hh
  have hc := rCj_comm (h2 h hh) ((g' ^ 2)⁻¹)
  have h1 : rCj y' ((g' ^ 2)⁻¹) = (x * v⁻¹ * x)⁻¹ * y * (x * v⁻¹ * x) := by
    dsimp [y', g', rCj]; rw [sq]; group
  have h3 : rCj ((g' ^ 2)⁻¹ * h * g' ^ 2) ((g' ^ 2)⁻¹) = h := by dsimp [rCj]; group
  rwa [h1, h3] at hc

end TwoCentralizations

/-! ## Section 3: Three-Point Pentagon Stabilizers & Three Shifts (`ThreeShifts.md`, `#302`) -/

/-- `n`-th derived subgroup `K^{(n)}` (`K^{(0)} = K`, `K^{(n+1)} = ⁅K^{(n)}, K^{(n)}⁆`). -/
def derivedSeriesStep {G : Type*} [Group G] : ℕ → Subgroup G → Subgroup G
  | 0, K => K
  | n + 1, K => ⁅derivedSeriesStep n K, derivedSeriesStep n K⁆

/-- The `5`-point stabilizer `W = {w : G | ∀ k : Fin 5, w • (g^k • x₀) = g^k • x₀}`. -/
def pentFiveStab (G Ω : Type*) [Group G] [MulAction G Ω] (g : G) (x₀ : Ω) : Subgroup G where
  carrier := {w : G | ∀ k : Fin 5, w • ((g ^ k.1) • x₀) = (g ^ k.1) • x₀}
  one_mem' := fun _ ↦ one_smul G _
  mul_mem' := fun {a b} ha hb k ↦ by rw [mul_smul, hb k, ha k]
  inv_mem' := fun {a} ha k ↦ by
    have h := congrArg (a⁻¹ • ·) (ha k)
    rwa [inv_smul_smul, eq_comm] at h

/-- The `3`-point stabilizer `M_{i,j} = {m : G | ∀ k ∉ {i, j}, m • (g^k • x₀) = g^k • x₀}`. -/
def pentThreeStab (G Ω : Type*) [Group G] [MulAction G Ω] (g : G) (x₀ : Ω) (i j : Fin 5) :
    Subgroup G where
  carrier := {m : G | ∀ k : Fin 5, k ≠ i → k ≠ j → m • ((g ^ k.1) • x₀) = (g ^ k.1) • x₀}
  one_mem' := fun _ _ _ ↦ one_smul G _
  mul_mem' := fun {a b} ha hb k hki hkj ↦ by rw [mul_smul, hb k hki hkj, ha k hki hkj]
  inv_mem' := fun {a} ha k hki hkj ↦ by
    have h := congrArg (a⁻¹ • ·) (ha k hki hkj)
    rwa [inv_smul_smul, eq_comm] at h

/-- Iterated shift-commutator sequence `H[0] = H`, `H[n+1] = ⁅H[n], g H[n] g⁻¹⁆`
(`ThreeShifts.md` §6). -/
def iteratedShiftComm {G : Type*} [Group G] (g : G) : ℕ → Subgroup G → Subgroup G
  | 0, H => H
  | n + 1, H =>
      let Hn := iteratedShiftComm g n H
      ⁅Hn, Hn.map (MulAut.conj g).toMonoidHom⁆

section ThreeShifts

private lemma derivedSeriesStep_le {G : Type*} [Group G] (n : ℕ) (K : Subgroup G) :
    derivedSeriesStep n K ≤ K := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    dsimp [derivedSeriesStep]
    refine (?_ : ⁅derivedSeriesStep n K, derivedSeriesStep n K⁆ ≤ derivedSeriesStep n K).trans ih
    rw [Subgroup.commutator_def, Subgroup.closure_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [commutatorElement_def]
    exact (derivedSeriesStep n K).mul_mem
      ((derivedSeriesStep n K).mul_mem ((derivedSeriesStep n K).mul_mem ha hb)
        ((derivedSeriesStep n K).inv_mem ha))
      ((derivedSeriesStep n K).inv_mem hb)

private lemma derivedSeriesStep_mono {G : Type*} [Group G] {H K : Subgroup G} (h : H ≤ K) (n : ℕ) :
    derivedSeriesStep n H ≤ derivedSeriesStep n K := by
  induction n with
  | zero => exact h
  | succ n ih =>
    dsimp [derivedSeriesStep]
    exact Subgroup.commutator_mono ih ih

private lemma derivedSeriesStep_map {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (f : G₁ →* G₂) (n : ℕ) (K : Subgroup G₁) :
    (derivedSeriesStep n K).map f = derivedSeriesStep n (K.map f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [derivedSeriesStep]
    rw [Subgroup.map_commutator, ih]

private lemma derivedSeriesStep_eq_self_of_perfect {G : Type*} [Group G] {K : Subgroup G}
    (hK : ⁅K, K⁆ = K) (n : ℕ) : derivedSeriesStep n K = K := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [derivedSeriesStep]
    rw [ih, hK]

private lemma pentStab_reparam {G Ω : Type*} [Group G] [MulAction G Ω] (h5 : IsExponentFive G)
    (g : G) (x₀ : Ω) {i j : Fin 5} (hij : i ≠ j) :
    let s : Fin 5 := j - i
    pentFiveStab G Ω g x₀ = pentFiveStab G Ω (g ^ s.1) ((g ^ i.1) • x₀) ∧
      pentThreeStab G Ω g x₀ i j = pentThreeStab G Ω (g ^ s.1) ((g ^ i.1) • x₀) 0 1 := by
  intro s
  have hs0 : s ≠ 0 := sub_ne_zero.mpr hij.symm
  have hpow_mod : ∀ n : ℕ, g ^ (n % 5) = g ^ n := by
    intro n
    have hdiv : n = n % 5 + 5 * (n / 5) := (Nat.mod_add_div n 5).symm
    conv_rhs => rw [hdiv, pow_add, pow_mul, h5 g, one_pow, mul_one]
  have hmod_all : ∀ a r b : Fin 5, (a + r * b).1 = (b.1 * r.1 + a.1) % 5 := by decide
  have hpt : ∀ r : Fin 5,
      ((g ^ s.1) ^ r.1) • ((g ^ i.1) • x₀) = (g ^ ((i + r * s).1)) • x₀ := by
    intro r
    rw [← mul_smul, ← pow_mul, ← pow_add, ← hpow_mod (s.1 * r.1 + i.1), ← hmod_all i r s]
  have hsurj : ∀ k : Fin 5, ∃ r : Fin 5, i + r * s = k := by
    have hfin : ∀ (a b c : Fin 5), b ≠ 0 → ∃ r : Fin 5, a + r * b = c := by decide
    exact fun k ↦ hfin i s k hs0
  have hr_ne : ∀ r : Fin 5, (i + r * s ≠ i ↔ r ≠ 0) ∧ (i + r * s ≠ j ↔ r ≠ 1) := by
    have hfin : ∀ (a b r : Fin 5), a ≠ b →
        ((a + r * (b - a) ≠ a ↔ r ≠ 0) ∧ (a + r * (b - a) ≠ b ↔ r ≠ 1)) := by decide
    exact fun r ↦ hfin i j r hij
  constructor
  · ext w
    constructor
    · intro hw r
      rw [hpt r]
      exact hw (i + r * s)
    · intro hw k
      obtain ⟨r, rfl⟩ := hsurj k
      rw [← hpt r]
      exact hw r
  · ext m
    constructor
    · intro hm r hr0 hr1
      rw [hpt r]
      exact hm (i + r * s) ((hr_ne r).1.mpr hr0) ((hr_ne r).2.mpr hr1)
    · intro hm k hki hkj
      obtain ⟨r, rfl⟩ := hsurj k
      rw [← hpt r]
      exact hm r ((hr_ne r).1.mp hki) ((hr_ne r).2.mp hkj)

private lemma pentThree01_flip_and_normal {G Ω : Type*} [Group G] [MulAction G Ω]
    (h5 : IsExponentFive G) (g : G) (x₀ : Ω) :
    let W := pentFiveStab G Ω g x₀
    let M := pentThreeStab G Ω g x₀ 0 1
    (∀ m ∈ M, m • ((g ^ 1) • x₀) = g • (m⁻¹ • x₀)) ∧
      (∀ m ∈ M, m • x₀ = x₀ → m ∈ W) ∧
      (∀ m ∈ M, m • ((g ^ 1) • x₀) = (g ^ 1) • x₀ → m ∈ W) ∧
      (∀ m ∈ M, ∀ w ∈ W, m * w * m⁻¹ ∈ W) := by
  intro W M
  let p : Fin 5 → Ω := fun r ↦ (g ^ r.1) • x₀
  have hp_step : ∀ r : Fin 5, g • p r = p (r + 1) := by
    intro r
    dsimp [p]
    rw [← mul_smul, ← pow_succ']
    fin_cases r
    · rfl
    · rfl
    · rfl
    · rfl
    · change (g ^ 5) • x₀ = (g ^ 0) • x₀
      rw [h5 g, pow_zero]
  have hp_back : ∀ r : Fin 5, g⁻¹ • p (r + 1) = p r := by
    intro r
    rw [← hp_step r, inv_smul_smul]
  have hflip : ∀ m ∈ M, m • p 1 = g • (m⁻¹ • p 0) := by
    intro m hm
    let f := g⁻¹ * m
    have hf4 : f • p 4 = p 3 := by
      dsimp [f]; rw [mul_smul, hm 4 (by decide) (by decide)]; exact hp_back 3
    have hf3 : f • p 3 = p 2 := by
      dsimp [f]; rw [mul_smul, hm 3 (by decide) (by decide)]; exact hp_back 2
    have hf2 : f • p 2 = p 1 := by
      dsimp [f]; rw [mul_smul, hm 2 (by decide) (by decide)]; exact hp_back 1
    have hf5 : (f ^ 5) • p 4 = p 4 := by rw [h5 f, one_smul]
    have hstep_f : ∀ (k : ℕ) (x : Ω), (f ^ (k + 1)) • x = f • ((f ^ k) • x) := by
      intro k x; rw [pow_succ', mul_smul]
    have hpow : (f ^ 5) • p 4 = f • (f • p 1) := by
      rw [hstep_f 4, hstep_f 3, hstep_f 2, hstep_f 1, pow_one, hf4, hf3, hf2]
    rw [hf5] at hpow
    have hfinv : f⁻¹ • p 4 = f • p 1 := by
      conv_lhs => rw [hpow]
      rw [inv_smul_smul]
    have hfinv_eval : f⁻¹ • p 4 = m⁻¹ • p 0 := by
      have hfi : f⁻¹ = m⁻¹ * g := by dsimp [f]; group
      rw [hfi, mul_smul, hp_step 4]
      rfl
    rw [hfinv_eval] at hfinv
    dsimp [f] at hfinv
    rw [mul_smul] at hfinv
    have hg_app := congrArg (g • ·) hfinv.symm
    rwa [smul_inv_smul] at hg_app
  have hfix0 : ∀ m ∈ M, m • p 0 = p 0 → m ∈ W := by
    intro m hm hm0 k
    fin_cases k
    · exact hm0
    · have hminv0 : m⁻¹ • p 0 = p 0 := by
        have h := congrArg (m⁻¹ • ·) hm0
        rwa [inv_smul_smul, eq_comm] at h
      change m • p 1 = p 1
      rw [hflip m hm, hminv0, hp_step 0]
      rfl
    · exact hm 2 (by decide) (by decide)
    · exact hm 3 (by decide) (by decide)
    · exact hm 4 (by decide) (by decide)
  have hfix1 : ∀ m ∈ M, m • p 1 = p 1 → m ∈ W := by
    intro m hm hm1
    apply hfix0 m hm
    have h1 := hflip m hm
    rw [hm1] at h1
    have h2 := congrArg (g⁻¹ • ·) h1
    have hb0 : g⁻¹ • p 1 = p 0 := by simpa using hp_back 0
    rw [inv_smul_smul, hb0] at h2
    have h3 := congrArg (m • ·) h2
    rwa [smul_inv_smul] at h3
  have hnorm : ∀ m ∈ M, ∀ w ∈ W, m * w * m⁻¹ ∈ W := by
    intro m hm w hw
    have hwM : w ∈ M := fun k _ _ ↦ hw k
    let h := m * w
    have hhM : h ∈ M := M.mul_mem hm hwM
    have hhm_M : h * m⁻¹ ∈ M := M.mul_mem hhM (M.inv_mem hm)
    have hinv_in_W : h⁻¹ * m ∈ W := by
      have heq : h⁻¹ * m = w⁻¹ := by dsimp [h]; group
      rw [heq]; exact W.inv_mem hw
    have hp1_eq : m • p 1 = h • p 1 := by
      have h1 : (h⁻¹ * m) • p 1 = p 1 := hinv_in_W 1
      rw [mul_smul] at h1
      have h2 := congrArg (h • ·) h1
      rwa [smul_inv_smul] at h2
    rw [hflip m hm, hflip h hhM] at hp1_eq
    have hp0_eq : m⁻¹ • p 0 = h⁻¹ • p 0 := by
      have h2 := congrArg (g⁻¹ • ·) hp1_eq
      rwa [inv_smul_smul, inv_smul_smul] at h2
    have hfix_hm : (h * m⁻¹) • p 0 = p 0 := by
      rw [mul_smul, hp0_eq, smul_inv_smul]
    have hres := hfix0 (h * m⁻¹) hhm_M hfix_hm
    simpa [h, mul_assoc] using hres
  exact ⟨fun m hm ↦ by simpa [p] using hflip m hm,
    fun m hm h0 ↦ hfix0 m hm (by simpa [p] using h0),
    fun m hm h1 ↦ hfix1 m hm (by simpa [p] using h1),
    hnorm⟩

/-- **Three-Point Pentagon Stabilizer Theorem (`W ◁ M_{i,j}` and `M_{i,j}^{(5)} ≤ W`)**
(`ThreeShifts.md` §§1–3, `TS302.1`): In any action of a group `G` of exponent dividing `5` on `Ω`,
for any `g : G`, `x₀ : Ω`, and distinct residues `i ≠ j : Fin 5`, the `5`-point stabilizer
`W = pentFiveStab G Ω g x₀` is normal in `M_{i,j} = pentThreeStab G Ω g x₀ i j`, and the `5`-th
derived subgroup `derivedSeriesStep 5 M_{i,j}` is contained in `W`. -/
theorem exponent_five_three_point_stab_derived_five {G Ω : Type*} [Group G] [MulAction G Ω]
    (h5 : IsExponentFive G) (g : G) (x₀ : Ω) {i j : Fin 5} (hij : i ≠ j) :
    ((pentFiveStab G Ω g x₀).subgroupOf (pentThreeStab G Ω g x₀ i j)).Normal ∧
      derivedSeriesStep 5 (pentThreeStab G Ω g x₀ i j) ≤ pentFiveStab G Ω g x₀ := by
  -- Reduce general `(i, j)` to `(0, 1)` via `pentStab_reparam`:
  suffices h01 : ∀ (g₀ : G) (z₀ : Ω),
      ((pentFiveStab G Ω g₀ z₀).subgroupOf (pentThreeStab G Ω g₀ z₀ 0 1)).Normal ∧
        derivedSeriesStep 5 (pentThreeStab G Ω g₀ z₀ 0 1) ≤ pentFiveStab G Ω g₀ z₀ by
    obtain ⟨hW_eq, hM_eq⟩ := pentStab_reparam h5 g x₀ hij
    rw [hW_eq, hM_eq]
    exact h01 (g ^ ((j - i).1)) ((g ^ i.1) • x₀)
  intro g₀ z₀
  let W := pentFiveStab G Ω g₀ z₀
  let A₀ := pentThreeStab G Ω g₀ z₀ 0 1
  let B₀ := pentThreeStab G Ω g₀ z₀ 1 2
  let N₀ := pentThreeStab G Ω g₀ z₀ 0 2
  obtain ⟨hflipA, hfix0A, hfix1A, hAnormW⟩ := pentThree01_flip_and_normal h5 g₀ z₀
  have hW_norm_M : ∀ {u v : Fin 5}, u ≠ v →
      ∀ m ∈ pentThreeStab G Ω g₀ z₀ u v, ∀ w ∈ W, m * w * m⁻¹ ∈ W := by
    intro u v huv m hm w hw
    dsimp only [W] at hw ⊢
    obtain ⟨hWu, hMu⟩ := pentStab_reparam h5 g₀ z₀ huv
    rw [hWu] at hw ⊢
    rw [hMu] at hm
    exact (pentThree01_flip_and_normal h5 (g₀ ^ ((v - u).1)) ((g₀ ^ u.1) • z₀)).2.2.2 m hm w hw
  refine ⟨⟨fun w hw m ↦ hAnormW m.1 m.2 w.1 hw⟩, ?_⟩
  let p : Fin 5 → Ω := fun r ↦ (g₀ ^ r.1) • z₀
  have hp0 : p 0 = z₀ := by dsimp [p]; rw [pow_zero, one_smul]
  have hp1 : p 1 = (g₀ ^ 1) • z₀ := rfl
  have hp_step : ∀ r : Fin 5, g₀ • p r = p (r + 1) := by
    intro r; dsimp [p]; rw [← mul_smul, ← pow_succ']
    fin_cases r
    · rfl
    · rfl
    · rfl
    · rfl
    · change (g₀ ^ 5) • z₀ = (g₀ ^ 0) • z₀; rw [h5 g₀, pow_zero]
  have hp_back : ∀ r : Fin 5, g₀⁻¹ • p (r + 1) = p r := by
    intro r; rw [← hp_step r, inv_smul_smul]
  have hs : ∀ (a b : Fin 5), a + 1 = b → g₀ • p a = p b := fun a b h ↦ h ▸ hp_step a
  have hb_step : ∀ (a b : Fin 5), a + 1 = b → g₀⁻¹ • p b = p a := fun a b h ↦ h ▸ hp_back a
  have hg_normW : (∀ w ∈ W, g₀ * w * g₀⁻¹ ∈ W) ∧ (∀ w ∈ W, g₀⁻¹ * w * g₀ ∈ W) := by
    refine ⟨fun w hw r ↦ ?_, fun w hw r ↦ ?_⟩
    · change (g₀ * w * g₀⁻¹) • p r = p r
      have hr : p r = p ((r - 1) + 1) := by rw [sub_add_cancel]
      rw [hr, mul_smul, mul_smul, hp_back (r - 1), hw (r - 1), hp_step (r - 1)]
    · change (g₀⁻¹ * w * g₀) • p r = p r
      rw [mul_smul, mul_smul, hp_step r, hw (r + 1), hp_back r]
  -- Ambient normalizer `E` of `W`:
  let E : Subgroup G :=
    { carrier := {u : G | (∀ w ∈ W, u * w * u⁻¹ ∈ W) ∧ (∀ w ∈ W, u⁻¹ * w * u ∈ W)}
      one_mem' := ⟨fun _ hw ↦ by simpa using hw, fun _ hw ↦ by simpa using hw⟩
      mul_mem' := fun {a b} ha hb ↦
        ⟨fun w hw ↦ by
          rw [show (a * b) * w * (a * b)⁻¹ = a * (b * w * b⁻¹) * a⁻¹ by group]
          exact ha.1 _ (hb.1 w hw),
         fun w hw ↦ by
          rw [show (a * b)⁻¹ * w * (a * b) = b⁻¹ * (a⁻¹ * w * a) * b by group]
          exact hb.2 _ (ha.2 w hw)⟩
      inv_mem' := fun {a} ha ↦
        ⟨fun w hw ↦ by simpa only [inv_inv] using ha.2 w hw,
         fun w hw ↦ by simpa only [inv_inv] using ha.1 w hw⟩ }
  have hgE : g₀ ∈ E := hg_normW
  have hA₀_le_E : A₀ ≤ E := fun m hm ↦
    ⟨hAnormW m hm, fun w hw ↦ by simpa only [inv_inv] using hAnormW m⁻¹ (A₀.inv_mem hm) w hw⟩
  have hB₀_le_E : B₀ ≤ E := fun m hm ↦
    ⟨hW_norm_M (by decide) m hm,
      fun w hw ↦ by simpa only [inv_inv] using hW_norm_M (by decide) m⁻¹ (B₀.inv_mem hm) w hw⟩
  have hN₀_le_E : N₀ ≤ E := fun m hm ↦
    ⟨hW_norm_M (by decide) m hm,
      fun w hw ↦ by simpa only [inv_inv] using hW_norm_M (by decide) m⁻¹ (N₀.inv_mem hm) w hw⟩
  -- Basic geometric relations among `A₀, B₀, N₀` before quotienting:
  have hconj_AB : ∀ a : G, a ∈ A₀ ↔ g₀ * a * g₀⁻¹ ∈ B₀ := by
    have hfin1 : ∀ k : Fin 5, k ≠ 1 → k - 1 ≠ 0 := by decide
    have hfin2 : ∀ k : Fin 5, k ≠ 2 → k - 1 ≠ 1 := by decide
    have hfin3 : ∀ k : Fin 5, k ≠ 0 → k + 1 ≠ 1 := by decide
    have hfin4 : ∀ k : Fin 5, k ≠ 1 → k + 1 ≠ 2 := by decide
    intro a
    constructor
    · intro ha k hk1 hk2
      change (g₀ * a * g₀⁻¹) • p k = p k
      have hk_eq : p k = p ((k - 1) + 1) := by rw [sub_add_cancel]
      rw [hk_eq, mul_smul, mul_smul, hp_back (k - 1),
        ha (k - 1) (hfin1 k hk1) (hfin2 k hk2), hp_step (k - 1)]
    · intro hb k hk0 hk1
      change a • p k = p k
      have h1 := hb (k + 1) (hfin3 k hk0) (hfin4 k hk1)
      change (g₀ * a * g₀⁻¹) • p (k + 1) = p (k + 1) at h1
      rw [mul_smul, mul_smul, hp_back k] at h1
      have h2 := congrArg (g₀⁻¹ • ·) h1
      rwa [inv_smul_smul, hp_back k] at h2
  have hAN_eq_W : A₀ ⊓ N₀ ≤ W := by
    intro x ⟨hxA, hxN⟩
    exact hfix1A x hxA (hxN 1 (by decide) (by decide))
  have hBN_eq_W : B₀ ⊓ N₀ ≤ W := by
    intro x ⟨hxB, hxN⟩
    have haA : g₀⁻¹ * x * g₀ ∈ A₀ := (hconj_AB (g₀⁻¹ * x * g₀)).mpr (by
      have heq : g₀ * (g₀⁻¹ * x * g₀) * g₀⁻¹ = x := by group
      rwa [heq])
    have ha0 : (g₀⁻¹ * x * g₀) • z₀ = z₀ := by
      rw [← hp0, mul_smul, mul_smul, hs 0 1 (by decide),
        hxN 1 (by decide) (by decide), hb_step 0 1 (by decide)]
    have haW : g₀⁻¹ * x * g₀ ∈ W := hfix0A _ haA ha0
    have hxW := hg_normW.1 _ haW
    have heq : g₀ * (g₀⁻¹ * x * g₀) * g₀⁻¹ = x := by group
    rwa [heq] at hxW
  have hAB_le_N₀ : ⁅A₀, B₀⁆ ≤ N₀ := by
    have hgk_p0 : ∀ q ∈ A₀, g₀ • (q • p 0) = q⁻¹ • p 1 := by
      intro q hq
      have h1 := hflipA q⁻¹ (A₀.inv_mem hq)
      rw [inv_inv, ← hp1, ← hp0] at h1
      exact h1.symm
    have hcomm_p1 : ∀ a ∈ A₀, ∀ b ∈ B₀, a • (b • p 1) = b • (a • p 1) := by
      intro a ha b hb
      let k := g₀⁻¹ * b * g₀
      have hk : k ∈ A₀ := (hconj_AB k).mpr (by
        have heq : g₀ * k * g₀⁻¹ = b := by dsimp [k]; group
        rwa [heq])
      have hb_eq : b = g₀ * k * g₀⁻¹ := by dsimp [k]; group
      have hl : a • (b • p 1) = (a * k⁻¹) • p 1 := by
        rw [hb_eq, mul_smul, mul_smul, hb_step 0 1 (by decide), hgk_p0 k hk, mul_smul]
      have hr : b • (a • p 1) = (a * k⁻¹) • p 1 := by
        have hf1 : a • p 1 = g₀ • (a⁻¹ • p 0) := by
          have h1 := hflipA a ha; rwa [← hp1, ← hp0] at h1
        have hcancel : g₀⁻¹ • (g₀ • (a⁻¹ • p 0)) = a⁻¹ • p 0 := inv_smul_smul g₀ (a⁻¹ • p 0)
        rw [hf1, hb_eq, mul_smul, mul_smul, hcancel, ← mul_smul k a⁻¹ (p 0),
          hgk_p0 (k * a⁻¹) (A₀.mul_mem hk (A₀.inv_mem ha))]
        rw [show (k * a⁻¹)⁻¹ = a * k⁻¹ by group]
      rw [hl, hr]
    rw [Subgroup.commutator_def, Subgroup.closure_le]
    rintro _ ⟨h, hh, b, hb, rfl⟩
    have hh' : h⁻¹ ∈ A₀ := A₀.inv_mem hh
    have hb' : b⁻¹ ∈ B₀ := B₀.inv_mem hb
    intro r hr0 hr2
    fin_cases r
    · exact (hr0 rfl).elim
    · change ⁅h, b⁆ • p 1 = p 1
      rw [commutatorElement_def, mul_smul, mul_smul, mul_smul,
        hcomm_p1 h⁻¹ hh' b⁻¹ hb', ← mul_smul, ← mul_smul, ← mul_smul,
        show h * b * b⁻¹ * h⁻¹ = 1 by group, one_smul]
    · exact (hr2 rfl).elim
    · change ⁅h, b⁆ • p 3 = p 3
      rw [commutatorElement_def, mul_smul, mul_smul, mul_smul,
        hb' 3 (by decide) (by decide), hh' 3 (by decide) (by decide),
        hb 3 (by decide) (by decide), hh 3 (by decide) (by decide)]
    · change ⁅h, b⁆ • p 4 = p 4
      rw [commutatorElement_def, mul_smul, mul_smul, mul_smul,
        hb' 4 (by decide) (by decide), hh' 4 (by decide) (by decide),
        hb 4 (by decide) (by decide), hh 4 (by decide) (by decide)]
  have hN₀_decomp : ∀ n ∈ N₀, ∃ h ∈ A₀, (g₀ * h * g₀⁻¹) * h = n := by
    intro n hn
    obtain ⟨_, hN_eq⟩ := pentStab_reparam h5 g₀ z₀ (i := 0) (j := 2) (by decide)
    have hn' : n ∈ pentThreeStab G Ω g₀ z₀ 0 2 := hn
    rw [hN_eq] at hn'
    have hn01 : n ∈ pentThreeStab G Ω (g₀ ^ 2) ((g₀ ^ 0) • z₀) 0 1 := by simpa using hn'
    have hflipN := (pentThree01_flip_and_normal h5 (g₀ ^ 2) ((g₀ ^ 0) • z₀)).1 n hn01
    have hflipN' : n • p 2 = (g₀ ^ 2) • (n⁻¹ • p 0) := by
      simpa [p, pow_zero, one_smul, pow_one] using hflipN
    let nc : ℕ → G := fun r ↦ (g₀ ^ r) * n * (g₀ ^ r)⁻¹
    let v := nc 2 * n
    have hv_p1 : v • p 1 = p 1 := by
      dsimp [v, nc]
      rw [mul_smul, hn 1 (by decide) (by decide), mul_smul, mul_smul]
      have hp1_back : (g₀ ^ 2)⁻¹ • p 1 = p 4 := by
        rw [sq, mul_inv_rev, mul_smul, hb_step 0 1 (by decide), hb_step 4 0 (by decide)]
      have hp4_fwd : (g₀ ^ 2) • p 4 = p 1 := by
        rw [sq, mul_smul, hs 4 0 (by decide), hs 0 1 (by decide)]
      rw [hp1_back, hn 4 (by decide) (by decide), hp4_fwd]
    have hv_p2 : v • p 2 = p 2 := by
      dsimp [v, nc]
      rw [mul_smul, hflipN', mul_smul, mul_smul, inv_smul_smul, smul_inv_smul]
      dsimp [p]
      rw [pow_zero, one_smul]
    have hv_p3 : v • p 3 = p 3 := by
      dsimp [v, nc]
      rw [mul_smul, hn 3 (by decide) (by decide), mul_smul, mul_smul]
      have hp3_back : (g₀ ^ 2)⁻¹ • p 3 = p 1 := by
        rw [sq, mul_inv_rev, mul_smul, hb_step 2 3 (by decide), hb_step 1 2 (by decide)]
      have hp1_fwd : (g₀ ^ 2) • p 1 = p 3 := by
        rw [sq, mul_smul, hs 1 2 (by decide), hs 2 3 (by decide)]
      rw [hp3_back, hn 1 (by decide) (by decide), hp1_fwd]
    let h := g₀ * v⁻¹ * g₀⁻¹
    have hv_inv : ∀ {x : Ω}, v • x = x → v⁻¹ • x = x := by
      intro x hx
      have h1 := congrArg (v⁻¹ • ·) hx
      rwa [inv_smul_smul, eq_comm] at h1
    have hhA : h ∈ A₀ := by
      intro r hr0 hr1
      fin_cases r
      · exact (hr0 rfl).elim
      · exact (hr1 rfl).elim
      · change h • p 2 = p 2
        dsimp [h]
        rw [mul_smul, mul_smul, hb_step 1 2 (by decide), hv_inv hv_p1, hs 1 2 (by decide)]
      · change h • p 3 = p 3
        dsimp [h]
        rw [mul_smul, mul_smul, hb_step 2 3 (by decide), hv_inv hv_p2, hs 2 3 (by decide)]
      · change h • p 4 = p 4
        dsimp [h]
        rw [mul_smul, mul_smul, hb_step 3 4 (by decide), hv_inv hv_p3, hs 3 4 (by decide)]
    refine ⟨h, hhA, ?_⟩
    have hg5 : g₀ ^ 5 = 1 := h5 g₀
    have hg_mod : ∀ m : ℕ, g₀ ^ m = g₀ ^ (m % 5) := by
      intro m
      have hdiv : m = m % 5 + 5 * (m / 5) := (Nat.mod_add_div m 5).symm
      conv_lhs => rw [hdiv, pow_add, pow_mul, hg5, one_pow, mul_one]
    have hnorm3 : n * nc 3 * nc 1 * nc 4 * nc 2 = 1 := by
      let u := g₀ ^ 3
      have hu5 : u ^ 5 = 1 := h5 u
      have h0 : n * (u * n * u⁻¹) * (u ^ 2 * n * (u ^ 2)⁻¹) *
          (u ^ 3 * n * (u ^ 3)⁻¹) * (u ^ 4 * n * (u ^ 4)⁻¹) =
          (n * u) ^ 5 * (u ^ 5)⁻¹ := by
        simp only [pow_succ, pow_zero, one_mul]; group
      rw [h5 (n * u), hu5, inv_one, mul_one] at h0
      dsimp [u] at h0
      rw [← pow_mul, ← pow_mul, ← pow_mul] at h0
      rw [hg_mod (3 * 2), hg_mod (3 * 3), hg_mod (3 * 4)] at h0
      exact h0
    have hprod_eq : (g₀ * h * g₀⁻¹) * h = (nc 3 * nc 1 * nc 4 * nc 2)⁻¹ := by
      dsimp [h, v, nc]
      simp only [pow_succ, pow_zero, one_mul]; group
      simp only [zpow_two, mul_assoc]
    rw [hprod_eq]
    exact (eq_inv_of_mul_eq_one_left (by simpa only [mul_assoc] using hnorm3)).symm
  -- Pass to the quotient `Q = ↥E ⧸ W₀`:
  let W₀ : Subgroup ↥E := W.subgroupOf E
  have _ : W₀.Normal := ⟨fun w hw e ↦ e.2.1 w.1 hw⟩
  let Q := ↥E ⧸ W₀
  let π : ↥E →* Q := QuotientGroup.mk' W₀
  have h5Q : IsExponentFive Q := by
    intro q
    obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective W₀ q
    rw [← map_pow, show e ^ 5 = 1 from Subtype.ext (h5 e.1), map_one]
  let gQ : Q := π ⟨g₀, hgE⟩
  let AE : Subgroup ↥E := A₀.subgroupOf E
  let BE : Subgroup ↥E := B₀.subgroupOf E
  let NE : Subgroup ↥E := N₀.subgroupOf E
  let A : Subgroup Q := AE.map π
  let B : Subgroup Q := BE.map π
  let N : Subgroup Q := NE.map π
  have hB_eq_conjA : B = A.map (MulAut.conj gQ).toMonoidHom := by
    ext q
    constructor
    · rintro ⟨⟨b, hbE⟩, hbB, rfl⟩
      let a := g₀⁻¹ * b * g₀
      have haA : a ∈ A₀ := (hconj_AB a).mpr (by
        have heq : g₀ * a * g₀⁻¹ = b := by dsimp [a]; group
        rwa [heq])
      refine ⟨π ⟨a, hA₀_le_E haA⟩, ⟨⟨a, hA₀_le_E haA⟩, haA, rfl⟩, ?_⟩
      change gQ * π ⟨a, hA₀_le_E haA⟩ * gQ⁻¹ = π ⟨b, hbE⟩
      rw [← map_inv, ← map_mul, ← map_mul]
      congr 1; apply Subtype.ext
      change g₀ * a * g₀⁻¹ = b; dsimp [a]; group
    · rintro ⟨_, ⟨⟨a, haE⟩, haA, rfl⟩, rfl⟩
      refine ⟨⟨g₀ * a * g₀⁻¹, hB₀_le_E ((hconj_AB a).mp haA)⟩, (hconj_AB a).mp haA, ?_⟩
      change π ⟨g₀ * a * g₀⁻¹, _⟩ = gQ * π ⟨a, haE⟩ * gQ⁻¹
      rw [← map_inv, ← map_mul, ← map_mul]
      rfl
  have hAN_bot : A ⊓ N = ⊥ := by
    rw [eq_bot_iff]
    rintro q ⟨⟨a, haA, rfl⟩, ⟨n, hnN, hna⟩⟩
    have hker : n * a⁻¹ ∈ W₀ := (QuotientGroup.eq_one_iff (n * a⁻¹)).mp (by
      change π (n * a⁻¹) = 1
      rw [map_mul, map_inv, hna, mul_inv_cancel])
    have hnW : n.1 ∈ W := by
      have ha_eq : n.1 = (n.1 * a.1⁻¹) * a.1 := by group
      have hwA : n.1 * a.1⁻¹ ∈ A₀ := fun k _ _ ↦ hker k
      have hnA : n.1 ∈ A₀ := ha_eq ▸ A₀.mul_mem hwA haA
      exact hAN_eq_W ⟨hnA, hnN⟩
    have h1 : π n = 1 := (QuotientGroup.eq_one_iff n).mpr hnW
    rw [← hna, h1]; exact Subgroup.one_mem ⊥
  have hC_le_N : ⁅A, B⁆ ≤ N := by
    dsimp [A, B]
    rw [← Subgroup.map_commutator]
    refine (Subgroup.map_mono ?_ : (⁅AE, BE⁆).map π ≤ NE.map π)
    rw [Subgroup.commutator_def, Subgroup.closure_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact hAB_le_N₀ (Subgroup.commutator_mem_commutator ha hb)
  have hN_decompQ : ∀ u ∈ N, ∃ a ∈ A, (gQ * a * gQ⁻¹) * a = u := by
    rintro _ ⟨n, hnN, rfl⟩
    obtain ⟨h, hhA, hprod⟩ := hN₀_decomp n.1 hnN
    let hE : ↥E := ⟨h, hA₀_le_E hhA⟩
    refine ⟨π hE, ⟨hE, hhA, rfl⟩, ?_⟩
    rw [← map_inv, ← map_mul, ← map_mul, ← map_mul]
    congr 1; apply Subtype.ext
    exact hprod
  -- Centers `X = Z(A)` and `Y = Z(B)` inside `Q`:
  let X : Subgroup Q :=
    { carrier := {x : Q | x ∈ A ∧ ∀ a' ∈ A, x * a' = a' * x}
      one_mem' := ⟨A.one_mem, fun _ _ ↦ by group⟩
      mul_mem' := fun {x₁ x₂} h1 h2 ↦
        ⟨A.mul_mem h1.1 h2.1, fun a' ha' ↦ by
          rw [mul_assoc, h2.2 a' ha', ← mul_assoc, h1.2 a' ha', mul_assoc]⟩
      inv_mem' := fun {x} hx ↦
        ⟨A.inv_mem hx.1, fun a' ha' ↦ by
          have h := congrArg (fun z ↦ x⁻¹ * z * x⁻¹) (hx.2 a' ha').symm
          simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one] using h⟩ }
  let Y : Subgroup Q :=
    { carrier := {y : Q | y ∈ B ∧ ∀ b' ∈ B, y * b' = b' * y}
      one_mem' := ⟨B.one_mem, fun _ _ ↦ by group⟩
      mul_mem' := fun {y₁ y₂} h1 h2 ↦
        ⟨B.mul_mem h1.1 h2.1, fun b' hb' ↦ by
          rw [mul_assoc, h2.2 b' hb', ← mul_assoc, h1.2 b' hb', mul_assoc]⟩
      inv_mem' := fun {y} hy ↦
        ⟨B.inv_mem hy.1, fun b' hb' ↦ by
          have h := congrArg (fun z ↦ y⁻¹ * z * y⁻¹) (hy.2 b' hb').symm
          simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one] using h⟩ }
  have hX_conj_Y : ∀ x ∈ X, gQ * x * gQ⁻¹ ∈ Y := by
    intro x ⟨hxA, hxZ⟩
    refine ⟨?_, ?_⟩
    · rw [hB_eq_conjA]; exact ⟨x, hxA, rfl⟩
    · intro b' hb'
      rw [hB_eq_conjA] at hb'
      obtain ⟨a', ha', rfl⟩ := hb'
      change (gQ * x * gQ⁻¹) * (gQ * a' * gQ⁻¹) = (gQ * a' * gQ⁻¹) * (gQ * x * gQ⁻¹)
      calc (gQ * x * gQ⁻¹) * (gQ * a' * gQ⁻¹)
          = gQ * (x * a') * gQ⁻¹ := by group
        _ = gQ * (a' * x) * gQ⁻¹ := by rw [hxZ a' ha']
        _ = (gQ * a' * gQ⁻¹) * (gQ * x * gQ⁻¹) := by group
  let C := ⁅A, B⁆
  have hC_in_YX : ∀ c ∈ C, ∃ y ∈ Y, ∃ x ∈ X, c = y * x := by
    intro c hc
    obtain ⟨a, haA, hprod⟩ := hN_decompQ c (hC_le_N hc)
    let b := gQ * a * gQ⁻¹
    have hbB : b ∈ B := by rw [hB_eq_conjA]; exact ⟨a, haA, rfl⟩
    have haX : a ∈ X := by
      refine ⟨haA, fun a' ha' ↦ ?_⟩
      have h_ainv : a⁻¹ = c⁻¹ * b := by rw [← hprod]; dsimp [b]; group
      have hcomm_in_C : ⁅a', a⁻¹⁆ ∈ C := by
        have hexp : ⁅a', c⁻¹ * b⁆ = (a' * c⁻¹ * a'⁻¹) * ⁅a', b⁆ * c := by
          simp only [commutatorElement_def]; group
        rw [h_ainv, hexp]
        have ht1 : a' * c⁻¹ * a'⁻¹ ∈ C := comm_normal_in_left A B a' ha' (C.inv_mem hc)
        have ht2 : ⁅a', b⁆ ∈ C := Subgroup.commutator_mem_commutator ha' hbB
        exact C.mul_mem (C.mul_mem ht1 ht2) hc
      have hcomm_in_A : ⁅a', a⁻¹⁆ ∈ A := by
        rw [commutatorElement_def]
        exact A.mul_mem (A.mul_mem (A.mul_mem ha' (A.inv_mem haA)) (A.inv_mem ha'))
          (A.inv_mem (A.inv_mem haA))
      have hcomm_one : ⁅a', a⁻¹⁆ = 1 := by
        have hm : ⁅a', a⁻¹⁆ ∈ A ⊓ N := ⟨hcomm_in_A, hC_le_N hcomm_in_C⟩
        rwa [hAN_bot, Subgroup.mem_bot] at hm
      have h2 : a' * a⁻¹ = a⁻¹ * a' := by
        calc a' * a⁻¹ = ⁅a', a⁻¹⁆ * (a⁻¹ * a') := by simp only [commutatorElement_def]; group
          _ = a⁻¹ * a' := by rw [hcomm_one, one_mul]
      calc a * a' = a * (a' * a⁻¹) * a := by group
        _ = a * (a⁻¹ * a') * a := by rw [h2]
        _ = a' * a := by group
    exact ⟨b, hX_conj_Y a haX, a, haX, hprod.symm⟩
  have hC_in_XY : ∀ c ∈ C, ∃ x ∈ X, ∃ y ∈ Y, c = x * y := by
    intro c hc
    obtain ⟨y, hy, x, hx, h1⟩ := hC_in_YX c⁻¹ (C.inv_mem hc)
    refine ⟨x⁻¹, X.inv_mem hx, y⁻¹, Y.inv_mem hy, ?_⟩
    have h2 := congrArg (fun z ↦ z⁻¹) h1
    simpa only [inv_inv, mul_inv_rev] using h2
  have hXY_swap : ∀ x ∈ X, ∀ y ∈ Y, ∃ y' ∈ Y, ∃ x' ∈ X, x * y = y' * x' := by
    intro x hx y hy
    have hc : ⁅y⁻¹, x⁆ ∈ C := by
      have hsw : ⁅y⁻¹, x⁆ = ⁅x, y⁻¹⁆⁻¹ := by simp only [commutatorElement_def]; group
      rw [hsw]
      exact C.inv_mem (Subgroup.commutator_mem_commutator hx.1 (B.inv_mem hy.1))
    obtain ⟨y₀, hy₀, x₀, hx₀, hceq⟩ := hC_in_YX ⁅y⁻¹, x⁆ hc
    refine ⟨y * y₀, Y.mul_mem hy hy₀, x₀ * x, X.mul_mem hx₀ hx, ?_⟩
    calc x * y = y * ⁅y⁻¹, x⁆ * x := by simp only [commutatorElement_def]; group
      _ = (y * y₀) * (x₀ * x) := by rw [hceq]; group
  have hYX_swap : ∀ y ∈ Y, ∀ x ∈ X, ∃ x' ∈ X, ∃ y' ∈ Y, y * x = x' * y' := by
    intro y hy x hx
    obtain ⟨y', hy', x', hx', heq⟩ := hXY_swap x⁻¹ (X.inv_mem hx) y⁻¹ (Y.inv_mem hy)
    refine ⟨x'⁻¹, X.inv_mem hx', y'⁻¹, Y.inv_mem hy', ?_⟩
    have h2 := congrArg (fun z ↦ z⁻¹) heq
    simpa only [inv_inv, mul_inv_rev] using h2
  -- Product subgroup `S = X * Y` and metabelian commutator `T = ⁅X, Y⁆` (Itô 1955):
  let S : Subgroup Q :=
    { carrier := {s : Q | ∃ x ∈ X, ∃ y ∈ Y, s = x * y}
      one_mem' := ⟨1, X.one_mem, 1, Y.one_mem, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨x₁, hx₁, y₁, hy₁, rfl⟩ ⟨x₂, hx₂, y₂, hy₂, rfl⟩
        obtain ⟨x₃, hx₃, y₃, hy₃, hsw⟩ := hYX_swap y₁ hy₁ x₂ hx₂
        refine ⟨x₁ * x₃, X.mul_mem hx₁ hx₃, y₃ * y₂, Y.mul_mem hy₃ hy₂, ?_⟩
        calc (x₁ * y₁) * (x₂ * y₂) = x₁ * (y₁ * x₂) * y₂ := by group
          _ = (x₁ * x₃) * (y₃ * y₂) := by rw [hsw]; group
      inv_mem' := by
        rintro _ ⟨x, hx, y, hy, rfl⟩
        obtain ⟨x', hx', y', hy', hsw⟩ := hYX_swap y⁻¹ (Y.inv_mem hy) x⁻¹ (X.inv_mem hx)
        refine ⟨x', hx', y', hy', ?_⟩
        rw [mul_inv_rev, hsw] }
  have hX_le_S : X ≤ S := fun x hx ↦ ⟨x, hx, 1, Y.one_mem, (mul_one x).symm⟩
  have hY_le_S : Y ≤ S := fun y hy ↦ ⟨1, X.one_mem, y, hy, (one_mul y).symm⟩
  have hC_le_S : C ≤ S := fun c hc ↦ hC_in_XY c hc
  let T := ⁅X, Y⁆
  have hX_conj_gen : ∀ u ∈ X, ∀ x ∈ X, ∀ y ∈ Y,
      ∃ y' ∈ Y, (∀ x₀ ∈ X, u * ⁅x₀, y⁆ * u⁻¹ = ⁅x₀, y'⁆) := by
    intro u hu x _ y hy
    obtain ⟨y', hy', u', hu', hsw⟩ := hXY_swap u hu y hy
    refine ⟨y', hy', fun x₀ hx₀ ↦ ?_⟩
    have hux : u * x₀ = x₀ * u := hu.2 x₀ hx₀.1
    have hu'x : u' * x₀⁻¹ = x₀⁻¹ * u' := hu'.2 x₀⁻¹ (A.inv_mem hx₀.1)
    have hu'x_inv : x₀⁻¹ * u'⁻¹ = u'⁻¹ * x₀⁻¹ := by
      calc x₀⁻¹ * u'⁻¹ = u'⁻¹ * (u' * x₀⁻¹) * u'⁻¹ := by group
        _ = u'⁻¹ * (x₀⁻¹ * u') * u'⁻¹ := by rw [hu'x]
        _ = u'⁻¹ * x₀⁻¹ := by group
    calc u * ⁅x₀, y⁆ * u⁻¹
        = (u * x₀) * y * x₀⁻¹ * (u * y)⁻¹ := by simp only [commutatorElement_def]; group
      _ = x₀ * (u * y) * x₀⁻¹ * (u * y)⁻¹ := by rw [hux]; group
      _ = x₀ * (y' * u') * x₀⁻¹ * (y' * u')⁻¹ := by rw [hsw]
      _ = x₀ * y' * (u' * (x₀⁻¹ * u'⁻¹)) * y'⁻¹ := by group
      _ = x₀ * y' * (u' * (u'⁻¹ * x₀⁻¹)) * y'⁻¹ := by rw [hu'x_inv]
      _ = ⁅x₀, y'⁆ := by simp only [commutatorElement_def]; group
  have hY_conj_gen : ∀ v ∈ Y, ∀ x ∈ X, ∀ y ∈ Y,
      ∃ x' ∈ X, (∀ y₀ ∈ Y, v * ⁅x, y₀⁆ * v⁻¹ = ⁅x', y₀⁆) := by
    intro v hv x hx _ _
    obtain ⟨x', hx', v', hv', hsw⟩ := hYX_swap v hv x hx
    refine ⟨x', hx', fun y₀ hy₀ ↦ ?_⟩
    have hvy : v * y₀ = y₀ * v := hv.2 y₀ hy₀.1
    have hvy_inv : y₀⁻¹ * v⁻¹ = v⁻¹ * y₀⁻¹ := by
      calc y₀⁻¹ * v⁻¹ = (v * y₀)⁻¹ := by group
        _ = (y₀ * v)⁻¹ := by rw [hvy]
        _ = v⁻¹ * y₀⁻¹ := by group
    have hv'y : v' * y₀ = y₀ * v' := hv'.2 y₀ hy₀.1
    calc v * ⁅x, y₀⁆ * v⁻¹
        = (v * x) * y₀ * (v * x)⁻¹ * v * (y₀⁻¹ * v⁻¹) := by
            simp only [commutatorElement_def]; group
      _ = (x' * v') * y₀ * (x' * v')⁻¹ * v * (v⁻¹ * y₀⁻¹) := by rw [hsw, hvy_inv]
      _ = x' * (v' * y₀) * v'⁻¹ * x'⁻¹ * y₀⁻¹ := by group
      _ = x' * (y₀ * v') * v'⁻¹ * x'⁻¹ * y₀⁻¹ := by rw [hv'y]
      _ = ⁅x', y₀⁆ := by simp only [commutatorElement_def]; group
  have hT_ab : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ * t₂ = t₂ * t₁ := by
    have hgen_comm : ∀ u ∈ X, ∀ v ∈ Y, ∀ x ∈ X, ∀ y ∈ Y,
        ⁅u, v⁆ * ⁅x, y⁆ = ⁅x, y⁆ * ⁅u, v⁆ := by
      intro u hu v hv x hx y hy
      let u₁ := u⁻¹
      let v₁ := v⁻¹
      have hu₁ : u₁ ∈ X := X.inv_mem hu
      have hv₁ : v₁ ∈ Y := Y.inv_mem hv
      obtain ⟨y', hy', hU_act⟩ := hX_conj_gen u₁ hu₁ x hx y hy
      obtain ⟨x', hx', hV_act⟩ := hY_conj_gen v₁ hv₁ x hx y hy
      have h1 : u₁ * (v₁ * ⁅x, y⁆ * v₁⁻¹) * u₁⁻¹ = ⁅x', y'⁆ := by
        rw [hV_act y hy, hU_act x' hx']
      have h2 : v₁ * (u₁ * ⁅x, y⁆ * u₁⁻¹) * v₁⁻¹ = ⁅x', y'⁆ := by
        rw [hU_act x hx, hV_act y' hy']
      have heq : (u₁ * v₁) * ⁅x, y⁆ * (u₁ * v₁)⁻¹ = (v₁ * u₁) * ⁅x, y⁆ * (v₁ * u₁)⁻¹ := by
        calc (u₁ * v₁) * ⁅x, y⁆ * (u₁ * v₁)⁻¹ = u₁ * (v₁ * ⁅x, y⁆ * v₁⁻¹) * u₁⁻¹ := by group
          _ = v₁ * (u₁ * ⁅x, y⁆ * u₁⁻¹) * v₁⁻¹ := h1.trans h2.symm
          _ = (v₁ * u₁) * ⁅x, y⁆ * (v₁ * u₁)⁻¹ := by group
      have hcomm_uv : ⁅u, v⁆ * ⁅x, y⁆ * ⁅u, v⁆⁻¹ = ⁅x, y⁆ := by
        calc ⁅u, v⁆ * ⁅x, y⁆ * ⁅u, v⁆⁻¹
            = (v₁ * u₁)⁻¹ * ((u₁ * v₁) * ⁅x, y⁆ * (u₁ * v₁)⁻¹) * (v₁ * u₁) := by
                dsimp [u₁, v₁]; simp only [commutatorElement_def]; group
          _ = (v₁ * u₁)⁻¹ * ((v₁ * u₁) * ⁅x, y⁆ * (v₁ * u₁)⁻¹) * (v₁ * u₁) := by rw [heq]
          _ = ⁅x, y⁆ := by group
      calc ⁅u, v⁆ * ⁅x, y⁆ = (⁅u, v⁆ * ⁅x, y⁆ * ⁅u, v⁆⁻¹) * ⁅u, v⁆ := by group
        _ = ⁅x, y⁆ * ⁅u, v⁆ := by rw [hcomm_uv]
    intro t₁ ht₁
    dsimp only [T] at ht₁
    rw [Subgroup.commutator_def] at ht₁
    refine Subgroup.closure_induction
      (fun _ ⟨u, hu, v, hv, heq⟩ t₂ ht₂ ↦ by
        subst heq
        dsimp only [T] at ht₂
        rw [Subgroup.commutator_def] at ht₂
        refine Subgroup.closure_induction
          (fun _ ⟨x, hx, y, hy, heq2⟩ ↦ by subst heq2; exact hgen_comm u hu v hv x hx y hy)
          (by group)
          (fun p₁ p₂ _ _ ih1 ih2 ↦ by rw [← mul_assoc, ih1, mul_assoc, ih2, ← mul_assoc])
          (fun p₁ _ ih1 ↦ by
            have h := congrArg (fun z ↦ p₁⁻¹ * z * p₁⁻¹) ih1.symm
            simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one] using h)
          ht₂)
      (fun _ _ ↦ by group)
      (fun p₁ p₂ _ _ ih1 ih2 t₂ ht₂ ↦ by
        rw [mul_assoc, ih2 t₂ ht₂, ← mul_assoc, ih1 t₂ ht₂, mul_assoc])
      (fun p₁ _ ih1 t₂ ht₂ ↦ by
        have h := congrArg (fun z ↦ p₁⁻¹ * z * p₁⁻¹) (ih1 t₂ ht₂).symm
        simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one] using h)
      ht₁
  have hS_norm_T : ∀ s ∈ S, ∀ t ∈ T, s * t * s⁻¹ ∈ T := by
    rintro _ ⟨x, hx, y, hy, rfl⟩ t ht
    have hy_t : y * t * y⁻¹ ∈ T := comm_normal_in_right X Y y hy ht
    rw [show (x * y) * t * (x * y)⁻¹ = x * (y * t * y⁻¹) * x⁻¹ by group]
    exact comm_normal_in_left X Y x hx hy_t
  have hSS_eq_T : ⁅S, S⁆ = T := by
    refine le_antisymm ?_ (Subgroup.commutator_mono hX_le_S hY_le_S)
    let TS : Subgroup ↥S := T.subgroupOf S
    have _ : TS.Normal := ⟨fun t ht s ↦ hS_norm_T s.1 s.2 t.1 ht⟩
    let πS : ↥S →* (↥S ⧸ TS) := QuotientGroup.mk' TS
    have hQS_comm : ∀ u v : ↥S, πS u * πS v = πS v * πS u := by
      rintro ⟨_, x₁, hx₁, y₁, hy₁, rfl⟩ ⟨_, x₂, hx₂, y₂, hy₂, rfl⟩
      have hx1 : (⟨x₁, hX_le_S hx₁⟩ : ↥S) * ⟨y₁, hY_le_S hy₁⟩ = ⟨x₁ * y₁, _⟩ := Subtype.ext rfl
      have hx2 : (⟨x₂, hX_le_S hx₂⟩ : ↥S) * ⟨y₂, hY_le_S hy₂⟩ = ⟨x₂ * y₂, _⟩ := Subtype.ext rfl
      rw [← hx1, ← hx2, map_mul, map_mul]
      have cxx : πS ⟨x₁, hX_le_S hx₁⟩ * πS ⟨x₂, hX_le_S hx₂⟩ =
          πS ⟨x₂, hX_le_S hx₂⟩ * πS ⟨x₁, hX_le_S hx₁⟩ := by
        rw [← map_mul, ← map_mul]
        congr 1; exact Subtype.ext (hx₁.2 x₂ hx₂.1)
      have cyy : πS ⟨y₁, hY_le_S hy₁⟩ * πS ⟨y₂, hY_le_S hy₂⟩ =
          πS ⟨y₂, hY_le_S hy₂⟩ * πS ⟨y₁, hY_le_S hy₁⟩ := by
        rw [← map_mul, ← map_mul]
        congr 1; exact Subtype.ext (hy₁.2 y₂ hy₂.1)
      have cxy : ∀ (x : Q) (hx : x ∈ X) (y : Q) (hy : y ∈ Y),
          πS ⟨x, hX_le_S hx⟩ * πS ⟨y, hY_le_S hy⟩ =
            πS ⟨y, hY_le_S hy⟩ * πS ⟨x, hX_le_S hx⟩ := by
        intro x hx y hy
        apply eq_of_div_eq_one
        have hdiv : πS ⟨x, hX_le_S hx⟩ * πS ⟨y, hY_le_S hy⟩ /
            (πS ⟨y, hY_le_S hy⟩ * πS ⟨x, hX_le_S hx⟩) =
            πS ⁅(⟨x, hX_le_S hx⟩ : ↥S), ⟨y, hY_le_S hy⟩⁆ := by
          simp only [commutatorElement_def, div_eq_mul_inv, map_mul, map_inv]; group
        rw [hdiv, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        exact Subgroup.commutator_mem_commutator hx hy
      calc (πS ⟨x₁, hX_le_S hx₁⟩ * πS ⟨y₁, hY_le_S hy₁⟩) *
            (πS ⟨x₂, hX_le_S hx₂⟩ * πS ⟨y₂, hY_le_S hy₂⟩)
          = πS ⟨x₁, hX_le_S hx₁⟩ * (πS ⟨y₁, hY_le_S hy₁⟩ * πS ⟨x₂, hX_le_S hx₂⟩) *
              πS ⟨y₂, hY_le_S hy₂⟩ := by group
        _ = (πS ⟨x₁, hX_le_S hx₁⟩ * πS ⟨x₂, hX_le_S hx₂⟩) *
              (πS ⟨y₁, hY_le_S hy₁⟩ * πS ⟨y₂, hY_le_S hy₂⟩) := by
              rw [← cxy x₂ hx₂ y₁ hy₁]; group
        _ = πS ⟨x₂, hX_le_S hx₂⟩ * (πS ⟨x₁, hX_le_S hx₁⟩ * πS ⟨y₂, hY_le_S hy₂⟩) *
              πS ⟨y₁, hY_le_S hy₁⟩ := by rw [cxx, cyy]; group
        _ = (πS ⟨x₂, hX_le_S hx₂⟩ * πS ⟨y₂, hY_le_S hy₂⟩) *
              (πS ⟨x₁, hX_le_S hx₁⟩ * πS ⟨y₁, hY_le_S hy₁⟩) := by
              rw [cxy x₁ hx₁ y₂ hy₂]; group
    rw [Subgroup.commutator_def, Subgroup.closure_le]
    rintro _ ⟨s₁, hs₁, s₂, hs₂, rfl⟩
    let u₁ : ↥S := ⟨s₁, hs₁⟩
    let u₂ : ↥S := ⟨s₂, hs₂⟩
    have h1 : πS ⁅u₁, u₂⁆ = 1 := by
      rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv, hQS_comm u₁ u₂]
      group
    exact (QuotientGroup.eq_one_iff ⁅u₁, u₂⁆).mp h1
  -- Both `A` and `B` normalize `S`, hence normalize `T = ⁅S, S⁆`:
  have hA_norm_S : ∀ a ∈ A, ∀ s ∈ S, a * s * a⁻¹ ∈ S := by
    rintro a ha _ ⟨x, hx, y, hy, rfl⟩
    have hx_fix : a * x * a⁻¹ = x := by
      rw [← hx.2 a ha]; group
    have hy_in : a * y * a⁻¹ ∈ S := by
      have heq : a * y * a⁻¹ = ⁅a, y⁆ * y := by simp only [commutatorElement_def]; group
      rw [heq]
      exact S.mul_mem (hC_le_S (Subgroup.commutator_mem_commutator ha hy.1)) (hY_le_S hy)
    rw [show a * (x * y) * a⁻¹ = (a * x * a⁻¹) * (a * y * a⁻¹) by group, hx_fix]
    exact S.mul_mem (hX_le_S hx) hy_in
  have hB_norm_S : ∀ b ∈ B, ∀ s ∈ S, b * s * b⁻¹ ∈ S := by
    rintro b hb _ ⟨x, hx, y, hy, rfl⟩
    have hy_fix : b * y * b⁻¹ = y := by
      rw [← hy.2 b hb]; group
    have hx_in : b * x * b⁻¹ ∈ S := by
      have heq : b * x * b⁻¹ = ⁅x, b⁆⁻¹ * x := by simp only [commutatorElement_def]; group
      rw [heq]
      exact S.mul_mem (S.inv_mem (hC_le_S (Subgroup.commutator_mem_commutator hx.1 hb)))
        (hX_le_S hx)
    rw [show b * (x * y) * b⁻¹ = (b * x * b⁻¹) * (b * y * b⁻¹) by group, hy_fix]
    exact S.mul_mem hx_in (hY_le_S hy)
  have hconj_T : ∀ (q : Q), (∀ s ∈ S, q * s * q⁻¹ ∈ S) → ∀ t ∈ T, q * t * q⁻¹ ∈ T := by
    intro q hqn t ht
    rw [← hSS_eq_T, Subgroup.commutator_def] at ht ⊢
    refine Subgroup.closure_induction
      (fun _ ⟨s₁, hs₁, s₂, hs₂, heq⟩ ↦ by
        subst heq
        rw [show q * ⁅s₁, s₂⁆ * q⁻¹ = ⁅q * s₁ * q⁻¹, q * s₂ * q⁻¹⁆ by
          simp only [commutatorElement_def]; group]
        exact Subgroup.subset_closure ⟨_, hqn s₁ hs₁, _, hqn s₂ hs₂, rfl⟩)
      (by simp)
      (fun u v _ _ ihu ihv ↦ by
        rw [show q * (u * v) * q⁻¹ = (q * u * q⁻¹) * (q * v * q⁻¹) by group]
        exact Subgroup.mul_mem _ ihu ihv)
      (fun u _ ihu ↦ by
        rw [show q * u⁻¹ * q⁻¹ = (q * u * q⁻¹)⁻¹ by group]
        exact Subgroup.inv_mem _ ihu)
      ht
  have hA_norm_T : ∀ a ∈ A, ∀ t ∈ T, a * t * a⁻¹ ∈ T := fun a ha ↦ hconj_T a (hA_norm_S a ha)
  have hB_norm_T : ∀ b ∈ B, ∀ t ∈ T, b * t * b⁻¹ ∈ T := fun b hb ↦ hconj_T b (hB_norm_S b hb)
  -- Check `⁅⁅A, A⁆, ⁅B, B⁆⁆ ≤ T` inside `N_Q(T) ⧸ T`:
  have hA'B'_le_T : ⁅⁅A, A⁆, ⁅B, B⁆⁆ ≤ T := by
    let NT : Subgroup Q :=
      { carrier := {q : Q | (∀ t ∈ T, q * t * q⁻¹ ∈ T) ∧ (∀ t ∈ T, q⁻¹ * t * q ∈ T)}
        one_mem' := ⟨fun _ ht ↦ by simpa using ht, fun _ ht ↦ by simpa using ht⟩
        mul_mem' := fun {u v} hu hv ↦
          ⟨fun t ht ↦ by
            rw [show (u * v) * t * (u * v)⁻¹ = u * (v * t * v⁻¹) * u⁻¹ by group]
            exact hu.1 _ (hv.1 t ht),
           fun t ht ↦ by
            rw [show (u * v)⁻¹ * t * (u * v) = v⁻¹ * (u⁻¹ * t * u) * v by group]
            exact hv.2 _ (hu.2 t ht)⟩
        inv_mem' := fun {u} hu ↦
          ⟨fun t ht ↦ by simpa only [inv_inv] using hu.2 t ht,
           fun t ht ↦ by simpa only [inv_inv] using hu.1 t ht⟩ }
    have hA_NT : A ≤ NT := fun a ha ↦
      ⟨hA_norm_T a ha, fun t ht ↦ by simpa only [inv_inv] using hA_norm_T a⁻¹ (A.inv_mem ha) t ht⟩
    have hB_NT : B ≤ NT := fun b hb ↦
      ⟨hB_norm_T b hb, fun t ht ↦ by simpa only [inv_inv] using hB_norm_T b⁻¹ (B.inv_mem hb) t ht⟩
    have hS_NT : S ≤ NT := fun s hs ↦
      ⟨hS_norm_T s hs, fun t ht ↦ by simpa only [inv_inv] using hS_norm_T s⁻¹ (S.inv_mem hs) t ht⟩
    let T₀ : Subgroup ↥NT := T.subgroupOf NT
    have _ : T₀.Normal := ⟨fun t ht n ↦ n.2.1 t.1 ht⟩
    let πT : ↥NT →* (↥NT ⧸ T₀) := QuotientGroup.mk' T₀
    let AT := (A.subgroupOf NT).map πT
    let BT := (B.subgroupOf NT).map πT
    let ST := (S.subgroupOf NT).map πT
    have hST_ab : ∀ u ∈ ST, ∀ v ∈ ST, u * v = v * u := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      apply eq_of_div_eq_one
      have hdiv : πT a * πT b / (πT b * πT a) = πT ⁅a, b⁆ := by
        simp only [commutatorElement_def, div_eq_mul_inv, map_mul, map_inv]; group
      rw [hdiv, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      have hm : ⁅a.1, b.1⁆ ∈ ⁅S, S⁆ := Subgroup.commutator_mem_commutator ha hb
      rwa [hSS_eq_T] at hm
    have hAT_norm : ∀ a ∈ AT, ∀ s ∈ ST, a * s * a⁻¹ ∈ ST := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨s, hs, rfl⟩
      refine ⟨⟨a.1 * s.1 * a.1⁻¹, hS_NT (hA_norm_S a.1 ha s.1 hs)⟩, hA_norm_S a.1 ha s.1 hs, ?_⟩
      change πT (a * s * a⁻¹) = πT a * πT s * (πT a)⁻¹
      simp only [map_mul, map_inv]
    have hBT_norm : ∀ b ∈ BT, ∀ s ∈ ST, b * s * b⁻¹ ∈ ST := by
      rintro _ ⟨b, hb, rfl⟩ _ ⟨s, hs, rfl⟩
      refine ⟨⟨b.1 * s.1 * b.1⁻¹, hS_NT (hB_norm_S b.1 hb s.1 hs)⟩, hB_norm_S b.1 hb s.1 hs, ?_⟩
      change πT (b * s * b⁻¹) = πT b * πT s * (πT b)⁻¹
      simp only [map_mul, map_inv]
    have hAB_ST : ⁅AT, BT⁆ ≤ ST := by
      dsimp [AT, BT]
      rw [← Subgroup.map_commutator]
      refine Subgroup.map_mono ?_
      rw [Subgroup.commutator_def, Subgroup.closure_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact hC_le_S (Subgroup.commutator_mem_commutator ha hb)
    have hstep1 : ⁅⁅AT, AT⁆, BT⁆ ≤ ⁅AT, ST⁆ :=
      derived_comm_le_step hST_ab le_rfl hAT_norm hAB_ST
    have hB_ATST : ∀ b ∈ BT, ∀ z ∈ ⁅AT, ST⁆, b * z * b⁻¹ ∈ ⁅AT, ST⁆ :=
      fun _ hb _ hz ↦ comm_other_norm hST_ab hAT_norm hBT_norm hAB_ST le_rfl hBT_norm hb hz
    have hstep2 : ⁅⁅BT, BT⁆, ⁅AT, AT⁆⁆ ≤ ⁅BT, ⁅AT, ST⁆⁆ :=
      derived_comm_le_step hST_ab
        (by
          rw [Subgroup.commutator_def, Subgroup.closure_le]
          rintro _ ⟨a, ha, s, hs, rfl⟩
          rw [commutatorElement_def]
          exact ST.mul_mem (hAT_norm a ha s hs) (ST.inv_mem hs))
        hB_ATST (Subgroup.commutator_comm ⁅AT, AT⁆ BT ▸ hstep1)
    have hBT_ATST_bot : ⁅BT, ⁅AT, ST⁆⁆ = ⊥ := by
      rw [eq_bot_iff, Subgroup.commutator_def, Subgroup.closure_le]
      rintro _ ⟨b, hb, z, hz, rfl⟩
      suffices hfix : b * z * b⁻¹ = z by
        change ⁅b, z⁆ ∈ (⊥ : Subgroup (↥NT ⧸ T₀))
        rw [Subgroup.mem_bot, commutatorElement_def, hfix, mul_inv_cancel]
      rw [Subgroup.commutator_def] at hz
      refine Subgroup.closure_induction
        (fun _ ⟨a, ha, s, hs, heq⟩ ↦ by
          subst heq
          obtain ⟨⟨a₀, ha₀_NT⟩, ha₀A, rfl⟩ := ha
          obtain ⟨⟨b₀, hb₀_NT⟩, hb₀B, rfl⟩ := hb
          obtain ⟨⟨s₀, hs₀_NT⟩, ⟨x₀, hx₀, y₀, hy₀, rfl⟩, rfl⟩ := hs
          let xN : ↥NT := ⟨x₀, hS_NT (hX_le_S hx₀)⟩
          let yN : ↥NT := ⟨y₀, hS_NT (hY_le_S hy₀)⟩
          have hs_split : πT ⟨x₀ * y₀, hs₀_NT⟩ = πT xN * πT yN := map_mul πT xN yN
          have hx_in : πT xN ∈ ST := ⟨xN, hX_le_S hx₀, rfl⟩
          have hy_in : πT yN ∈ ST := ⟨yN, hY_le_S hy₀, rfl⟩
          have ha_fix_x : πT ⟨a₀, ha₀_NT⟩ * πT xN * (πT ⟨a₀, ha₀_NT⟩)⁻¹ = πT xN := by
            rw [← map_inv, ← map_mul, ← map_mul]
            congr 1; apply Subtype.ext
            change a₀ * x₀ * a₀⁻¹ = x₀
            rw [← hx₀.2 a₀ ha₀A]; group
          have hb_fix_y : πT ⟨b₀, hb₀_NT⟩ * πT yN * (πT ⟨b₀, hb₀_NT⟩)⁻¹ = πT yN := by
            rw [← map_inv, ← map_mul, ← map_mul]
            congr 1; apply Subtype.ext
            change b₀ * y₀ * b₀⁻¹ = y₀
            rw [← hy₀.2 b₀ hb₀B]; group
          have has_eq : ⁅πT ⟨a₀, ha₀_NT⟩, πT ⟨x₀ * y₀, hs₀_NT⟩⁆ =
              ⁅πT ⟨a₀, ha₀_NT⟩, πT yN⁆ := by
            rw [hs_split]
            let aT := πT ⟨a₀, ha₀_NT⟩
            have hay_in : aT * πT yN * aT⁻¹ ∈ ST :=
              hAT_norm aT ⟨⟨a₀, ha₀_NT⟩, ha₀A, rfl⟩ (πT yN) hy_in
            calc ⁅aT, πT xN * πT yN⁆
                = ((aT * πT xN * aT⁻¹) * (aT * πT yN * aT⁻¹)) * (πT yN)⁻¹ * (πT xN)⁻¹ := by
                    simp only [commutatorElement_def]; group
              _ = (πT xN * ((aT * πT yN * aT⁻¹) * (πT yN)⁻¹)) * (πT xN)⁻¹ := by
                    rw [ha_fix_x]; group
              _ = (((aT * πT yN * aT⁻¹) * (πT yN)⁻¹) * πT xN) * (πT xN)⁻¹ := by
                    rw [hST_ab _ hx_in _ (ST.mul_mem hay_in (ST.inv_mem hy_in))]
              _ = ⁅aT, πT yN⁆ := by simp only [commutatorElement_def]; group
          rw [has_eq]
          let aT := πT ⟨a₀, ha₀_NT⟩
          let bT := πT ⟨b₀, hb₀_NT⟩
          have haT : aT ∈ AT := ⟨⟨a₀, ha₀_NT⟩, ha₀A, rfl⟩
          have hbT : bT ∈ BT := ⟨⟨b₀, hb₀_NT⟩, hb₀B, rfl⟩
          have hba_comm : bT * (aT * πT yN * aT⁻¹) * bT⁻¹ =
              aT * (bT * πT yN * bT⁻¹) * aT⁻¹ :=
            (comm_conj_on_abelian hST_ab hAT_norm hBT_norm hAB_ST haT hbT hy_in).symm
          calc bT * ⁅aT, πT yN⁆ * bT⁻¹
              = (bT * (aT * πT yN * aT⁻¹) * bT⁻¹) * (bT * πT yN * bT⁻¹)⁻¹ := by
                  simp only [commutatorElement_def]; group
            _ = (aT * πT yN * aT⁻¹) * (πT yN)⁻¹ := by rw [hba_comm, hb_fix_y]
            _ = ⁅aT, πT yN⁆ := (commutatorElement_def aT (πT yN)).symm)
        (by group)
        (fun u v _ _ ihu ihv ↦ by
          rw [show b * (u * v) * b⁻¹ = (b * u * b⁻¹) * (b * v * b⁻¹) by group, ihu, ihv])
        (fun u _ ihu ↦ by
          rw [show b * u⁻¹ * b⁻¹ = (b * u * b⁻¹)⁻¹ by group, ihu])
        hz
    have hcomm_bot : ⁅⁅AT, AT⁆, ⁅BT, BT⁆⁆ = ⊥ := by
      rw [Subgroup.commutator_comm]
      exact le_bot_iff.mp (hstep2.trans (hBT_ATST_bot ▸ le_rfl))
    have hA'le : ⁅A, A⁆ ≤ A := derivedSeriesStep_le 1 A
    have hB'le : ⁅B, B⁆ ≤ B := derivedSeriesStep_le 1 B
    rw [Subgroup.commutator_def, Subgroup.closure_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    let uN : ↥NT := ⟨u, hA_NT (hA'le hu)⟩
    let vN : ↥NT := ⟨v, hB_NT (hB'le hv)⟩
    have huAT : πT uN ∈ ⁅AT, AT⁆ := by
      dsimp [AT]
      rw [← Subgroup.map_commutator]
      refine Subgroup.mem_map.mpr ⟨uN, ?_, rfl⟩
      have hmapA : (A.subgroupOf NT).map NT.subtype = A :=
        Subgroup.map_subgroupOf_eq_of_le hA_NT
      have hcommA : (⁅A.subgroupOf NT, A.subgroupOf NT⁆).map NT.subtype = ⁅A, A⁆ := by
        rw [Subgroup.map_commutator, hmapA]
      have hu' : u ∈ (⁅A.subgroupOf NT, A.subgroupOf NT⁆).map NT.subtype := by rwa [hcommA]
      obtain ⟨w, hw, hw_eq⟩ := Subgroup.mem_map.mp hu'
      have hw_uN : w = uN := Subtype.ext hw_eq
      exact hw_uN ▸ hw
    have hvBT : πT vN ∈ ⁅BT, BT⁆ := by
      dsimp [BT]
      rw [← Subgroup.map_commutator]
      refine Subgroup.mem_map.mpr ⟨vN, ?_, rfl⟩
      have hmapB : (B.subgroupOf NT).map NT.subtype = B :=
        Subgroup.map_subgroupOf_eq_of_le hB_NT
      have hcommB : (⁅B.subgroupOf NT, B.subgroupOf NT⁆).map NT.subtype = ⁅B, B⁆ := by
        rw [Subgroup.map_commutator, hmapB]
      have hv' : v ∈ (⁅B.subgroupOf NT, B.subgroupOf NT⁆).map NT.subtype := by rwa [hcommB]
      obtain ⟨w, hw, hw_eq⟩ := Subgroup.mem_map.mp hv'
      have hw_vN : w = vN := Subtype.ext hw_eq
      exact hw_vN ▸ hw
    have hm : πT ⁅uN, vN⁆ ∈ ⁅⁅AT, AT⁆, ⁅BT, BT⁆⁆ := by
      rw [map_commutatorElement]
      exact Subgroup.commutator_mem_commutator huAT hvBT
    rw [hcomm_bot, Subgroup.mem_bot] at hm
    exact (QuotientGroup.eq_one_iff ⁅uN, vN⁆).mp hm
  -- Apply `exponent_five_second_derived_comm_on_abelian_trivial` to `(⁅A, A⁆, ⁅B, B⁆, T)` in `Q`:
  have hA'le : ⁅A, A⁆ ≤ A := derivedSeriesStep_le 1 A
  have hB'le : ⁅B, B⁆ ≤ B := derivedSeriesStep_le 1 B
  have hA3B3_bot : ⁅derivedSeriesStep 3 A, derivedSeriesStep 3 B⁆ = ⊥ :=
    exponent_five_second_derived_comm_on_abelian_trivial h5Q ⁅A, A⁆ ⁅B, B⁆ T hT_ab
      (fun u hu ↦ hA_norm_T u (hA'le hu)) (fun v hv ↦ hB_norm_T v (hB'le hv)) hA'B'_le_T
  -- `B^{(3)} = gQ * A^{(3)} * gQ⁻¹`, so `A^{(3)}` commutes with its `gQ⁻¹`-translate:
  let A3 := derivedSeriesStep 3 A
  have hB3_eq : derivedSeriesStep 3 B = A3.map (MulAut.conj gQ).toMonoidHom := by
    rw [hB_eq_conjA, ← derivedSeriesStep_map]
  have hadj_A3 : ∀ a ∈ A3, ∀ b ∈ A3, Commute a ((gQ⁻¹)⁻¹ * b * gQ⁻¹) := by
    intro a ha b hb
    have hb' : (gQ⁻¹)⁻¹ * b * gQ⁻¹ ∈ derivedSeriesStep 3 B := by
      rw [hB3_eq]
      refine ⟨b, hb, ?_⟩
      change gQ * b * gQ⁻¹ = (gQ⁻¹)⁻¹ * b * gQ⁻¹
      rw [inv_inv]
    have hc : ⁅a, (gQ⁻¹)⁻¹ * b * gQ⁻¹⁆ ∈ ⁅A3, derivedSeriesStep 3 B⁆ :=
      Subgroup.commutator_mem_commutator ha hb'
    rw [hA3B3_bot, Subgroup.mem_bot] at hc
    change a * ((gQ⁻¹)⁻¹ * b * gQ⁻¹) = ((gQ⁻¹)⁻¹ * b * gQ⁻¹) * a
    have h1 := congrArg (fun z ↦ z * ((gQ⁻¹)⁻¹ * b * gQ⁻¹) * a) hc
    dsimp [commutatorElement_def] at h1
    simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one, one_mul] using h1
  have h2engel_A3 : ∀ x y : ↥A3, Commute x ⁅x, y⁆ := fun x y ↦
    Subtype.ext (commuting_translate_two_engel h5Q A3 gQ⁻¹ hadj_A3 x.1 x.2 y.1 y.2)
  have h5A3 : IsExponentFive ↥A3 := fun x ↦ Subtype.ext (h5Q x.1)
  have hclass2_A3 : ∀ x y z : ↥A3, ⁅⁅x, y⁆, z⁆ = 1 :=
    two_engel_class_two_of_exp_five h5A3 h2engel_A3
  -- `A^{(4)} = ⁅A3, A3⁆` is central in `A3`, hence abelian, so `A^{(5)} = ⊥`:
  have hA4_ab : ∀ u ∈ ⁅A3, A3⁆, ∀ v ∈ A3, ⁅u, v⁆ = 1 := by
    intro u hu v hv
    rw [Subgroup.commutator_def] at hu
    suffices hp : u ∈ A3 ∧ ⁅u, v⁆ = 1 from hp.2
    refine Subgroup.closure_induction
      (fun _ ⟨x, hx, y, hy, heq⟩ ↦ by
        subst heq
        have hxyA3 : ⁅x, y⁆ ∈ A3 := by
          rw [commutatorElement_def]
          exact A3.mul_mem (A3.mul_mem (A3.mul_mem hx hy) (A3.inv_mem hx)) (A3.inv_mem hy)
        refine ⟨hxyA3, ?_⟩
        exact congrArg Subtype.val (hclass2_A3 ⟨x, hx⟩ ⟨y, hy⟩ ⟨v, hv⟩))
      ⟨A3.one_mem, by simp [commutatorElement_def]⟩
      (fun x y _ _ ihx ihy ↦ by
        refine ⟨A3.mul_mem ihx.1 ihy.1, ?_⟩
        have hm : ⁅x * y, v⁆ = (x * ⁅y, v⁆ * x⁻¹) * ⁅x, v⁆ := by
          simp only [commutatorElement_def]; group
        rw [hm, ihy.2, ihx.2]; group)
      (fun x _ ihx ↦ by
        refine ⟨A3.inv_mem ihx.1, ?_⟩
        have hi : ⁅x⁻¹, v⁆ = x⁻¹ * ⁅x, v⁆⁻¹ * x := by
          simp only [commutatorElement_def]; group
        rw [hi, ihx.2]; group)
      hu
  have hA5_bot : derivedSeriesStep 5 A = ⊥ := by
    change ⁅⁅A3, A3⁆, ⁅A3, A3⁆⁆ = ⊥
    rw [eq_bot_iff, Subgroup.commutator_def, Subgroup.closure_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    have hvA3 : v ∈ A3 := derivedSeriesStep_le 1 A3 hv
    exact Subgroup.mem_bot.mpr (hA4_ab u hu v hvA3)
  -- Pull back `derivedSeriesStep 5 A = ⊥` along `π` to `derivedSeriesStep 5 A₀ ≤ W`:
  have hAE_map : AE.map E.subtype = A₀ := Subgroup.map_subgroupOf_eq_of_le hA₀_le_E
  have hAE5_map : (derivedSeriesStep 5 AE).map E.subtype = derivedSeriesStep 5 A₀ := by
    rw [derivedSeriesStep_map, hAE_map]
  intro z hz
  obtain ⟨zE, hzE, rfl⟩ := hAE5_map ▸ hz
  have hπz : π zE ∈ derivedSeriesStep 5 A := by
    dsimp [A]
    rw [← derivedSeriesStep_map]
    exact Subgroup.mem_map_of_mem π hzE
  rw [hA5_bot, Subgroup.mem_bot] at hπz
  exact (QuotientGroup.eq_one_iff zE).mp hπz

private lemma derived_five_le_of_three_shifts_le {G : Type*} [Group G]
    (h5 : IsExponentFive G) (H Q : Subgroup G) (g : G) {u v : Fin 5} (huv : u ≠ v)
    (hle : ∀ k : Fin 5, k ≠ u → k ≠ v → H.map (MulAut.conj (g ^ k.1)).toMonoidHom ≤ Q)
    (j : Fin 5) :
    (derivedSeriesStep 5 H).map (MulAut.conj (g ^ j.1)).toMonoidHom ≤ Q := by
  let Ω := G ⧸ Q
  let x₀ : Ω := QuotientGroup.mk (s := Q) 1
  have hsmul_mk :
      ∀ a b : G, a • (QuotientGroup.mk (s := Q) b) = QuotientGroup.mk (s := Q) (a * b) :=
    fun _ _ ↦ rfl
  have hpow_inv : ∀ r : Fin 5, (g⁻¹) ^ r.1 = (g ^ r.1)⁻¹ := fun r ↦ inv_pow g r.1
  have hfix_iff : ∀ (m : G) (r : Fin 5),
      m • (((g⁻¹) ^ r.1) • x₀) = ((g⁻¹) ^ r.1) • x₀ ↔ (g ^ r.1) * m * (g ^ r.1)⁻¹ ∈ Q := by
    intro m r
    dsimp [x₀]
    rw [hsmul_mk, mul_one, hsmul_mk, QuotientGroup.eq, hpow_inv r, ← Q.inv_mem_iff]
    have hinv_eq : ((m * (g ^ r.1)⁻¹)⁻¹ * (g ^ r.1)⁻¹)⁻¹ = (g ^ r.1) * m * (g ^ r.1)⁻¹ := by group
    rw [hinv_eq]
  have hH_le_M : H ≤ pentThreeStab G Ω g⁻¹ x₀ u v := by
    intro h hh k hku hkv
    rw [hfix_iff h k]
    exact hle k hku hkv ⟨h, hh, rfl⟩
  have hH5_le_W : derivedSeriesStep 5 H ≤ pentFiveStab G Ω g⁻¹ x₀ :=
    (derivedSeriesStep_mono hH_le_M 5).trans
      (exponent_five_three_point_stab_derived_five h5 g⁻¹ x₀ huv).2
  rintro _ ⟨w, hw, rfl⟩
  change (g ^ j.1) * w * (g ^ j.1)⁻¹ ∈ Q
  rw [← hfix_iff w j]
  exact hH5_le_W hw j

/-- **Three Shifts Contain All Fifth-Derived Shifts** (`ThreeShifts.md`, `TS302.1`): In any group
`G` of exponent dividing `5`, for any subgroup `H ≤ G`, `g : G`, and `I : Finset (Fin 5)` with
`3 ≤ I.card`, every shift `(g ^ j.1) H^{(5)} (g ^ j.1)⁻¹` (`j : Fin 5`) is contained in the join
`⨆ i ∈ I, (g ^ i.1) H (g ^ i.1)⁻¹`. -/
theorem exponent_five_three_shifts_derived_five_le {G : Type*} [Group G]
    (h5 : IsExponentFive G) (H : Subgroup G) (g : G)
    (I : Finset (Fin 5)) (hI : 3 ≤ I.card) (j : Fin 5) :
    (derivedSeriesStep 5 H).map (MulAut.conj (g ^ j.1)).toMonoidHom ≤
      ⨆ i ∈ I, H.map (MulAut.conj (g ^ i.1)).toMonoidHom := by
  have hcompl : ∃ u v : Fin 5, u ≠ v ∧ ∀ k : Fin 5, k ≠ u → k ≠ v → k ∈ I := by
    have hfin : ∀ T : Finset (Fin 5), 3 ≤ T.card →
        ∃ u v : Fin 5, u ≠ v ∧ ∀ k : Fin 5, k ≠ u → k ≠ v → k ∈ T := by decide
    exact hfin I hI
  obtain ⟨u, v, huv, hmemI⟩ := hcompl
  exact derived_five_le_of_three_shifts_le h5 H
    (⨆ i ∈ I, H.map (MulAut.conj (g ^ i.1)).toMonoidHom) g huv
    (fun k hku hkv ↦ le_iSup_of_le k (le_iSup_of_le (hmemI k hku hkv) le_rfl)) j

/-- **Any Three Shifts of a Perfect Subgroup Generate All Five** (`ThreeShifts.md`, `TS302.1`):
In any group `G` of exponent dividing `5`, if `H ≤ G` is perfect (`⁅H, H⁆ = H`) and
`I : Finset (Fin 5)` satisfies `3 ≤ I.card`, then
`⨆ i ∈ I, (g ^ i.1) H (g ^ i.1)⁻¹ = ⨆ j : Fin 5, (g ^ j.1) H (g ^ j.1)⁻¹`. -/
theorem exponent_five_three_shifts_generate_five {G : Type*} [Group G]
    (h5 : IsExponentFive G) (H : Subgroup G) (hH : ⁅H, H⁆ = H) (g : G)
    (I : Finset (Fin 5)) (hI : 3 ≤ I.card) :
    (⨆ i ∈ I, H.map (MulAut.conj (g ^ i.1)).toMonoidHom) =
      (⨆ j : Fin 5, H.map (MulAut.conj (g ^ j.1)).toMonoidHom) := by
  refine le_antisymm ?_ ?_
  · exact iSup₂_le fun i _ ↦ le_iSup (fun j : Fin 5 ↦ H.map (MulAut.conj (g ^ j.1)).toMonoidHom) i
  · refine iSup_le fun j ↦ ?_
    have hle := exponent_five_three_shifts_derived_five_le h5 H g I hI j
    rwa [derivedSeriesStep_eq_self_of_perfect hH 5] at hle

private lemma shift_join_conj_mem {G : Type*} [Group G] (h5 : IsExponentFive G)
    (L : Subgroup G) (u : G) :
    let Pu := ⨆ j : Fin 5, L.map (MulAut.conj (u ^ j.1)).toMonoidHom
    ∀ p ∈ Pu, u * p * u⁻¹ ∈ Pu ∧ u⁻¹ * p * u ∈ Pu := by
  intro Pu
  have hpow_mod : ∀ n : ℕ, u ^ (n % 5) = u ^ n := by
    intro n
    have hdiv : n = n % 5 + 5 * (n / 5) := (Nat.mod_add_div n 5).symm
    conv_rhs => rw [hdiv, pow_add, pow_mul, h5 u, one_pow, mul_one]
  have hmap_u : Pu.map (MulAut.conj u).toMonoidHom ≤ Pu := by
    dsimp [Pu]; rw [Subgroup.map_iSup]
    refine iSup_le fun j ↦ ?_
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    have h1 : u * (u ^ j.1 * k * (u ^ j.1)⁻¹) * u⁻¹ =
        u ^ ((j + 1 : Fin 5).1) * k * (u ^ ((j + 1 : Fin 5).1))⁻¹ := by
      have hm : (j + 1 : Fin 5).1 = (j.1 + 1) % 5 := by fin_cases j <;> rfl
      rw [hm, hpow_mod (j.1 + 1), pow_succ']; group
    exact le_iSup (fun r : Fin 5 ↦ L.map (MulAut.conj (u ^ r.1)).toMonoidHom) (j + 1)
      ⟨k, hk, h1.symm⟩
  have hmap_uinv : Pu.map (MulAut.conj u⁻¹).toMonoidHom ≤ Pu := by
    dsimp [Pu]; rw [Subgroup.map_iSup]
    refine iSup_le fun j ↦ ?_
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    have h1 : u⁻¹ * (u ^ j.1 * k * (u ^ j.1)⁻¹) * u⁻¹⁻¹ =
        u ^ ((j + 4 : Fin 5).1) * k * (u ^ ((j + 4 : Fin 5).1))⁻¹ := by
      have hui : u⁻¹ = u ^ 4 := by
        apply mul_left_cancel (a := u); rw [mul_inv_cancel, ← pow_succ', h5 u]
      have hm : (j + 4 : Fin 5).1 = (j.1 + 4) % 5 := by fin_cases j <;> rfl
      rw [hm, hpow_mod (j.1 + 4), pow_add]
      have hc : u⁻¹ * u ^ j.1 = u ^ j.1 * u⁻¹ := by
        rw [hui, ← pow_add, ← pow_add, add_comm]
      calc u⁻¹ * (u ^ j.1 * k * (u ^ j.1)⁻¹) * u⁻¹⁻¹
          = (u⁻¹ * u ^ j.1) * k * (u⁻¹ * u ^ j.1)⁻¹ := by group
        _ = (u ^ j.1 * u⁻¹) * k * (u ^ j.1 * u⁻¹)⁻¹ := by rw [hc]
        _ = (u ^ j.1 * u ^ 4) * k * (u ^ j.1 * u ^ 4)⁻¹ := by rw [← hui]
    exact le_iSup (fun r : Fin 5 ↦ L.map (MulAut.conj (u ^ r.1)).toMonoidHom) (j + 4)
      ⟨k, hk, h1.symm⟩
  intro p hp
  exact ⟨hmap_u ⟨p, hp, rfl⟩,
    hmap_uinv ⟨p, hp, by change u⁻¹ * p * u⁻¹⁻¹ = u⁻¹ * p * u; rw [inv_inv]⟩⟩

private lemma normalizer_of_two_consec_shifts {G : Type*} [Group G]
    (h5 : IsExponentFive G) (H : Subgroup G) (hH : ⁅H, H⁆ = H) (g y : G)
    (hy0 : ∀ h ∈ H, y * h * y⁻¹ ∈ H ∧ y⁻¹ * h * y ∈ H)
    (hy1 : ∀ h ∈ H.map (MulAut.conj g).toMonoidHom,
      y * h * y⁻¹ ∈ H.map (MulAut.conj g).toMonoidHom ∧
        y⁻¹ * h * y ∈ H.map (MulAut.conj g).toMonoidHom) :
    let P := ⨆ j : Fin 5, H.map (MulAut.conj (g ^ j.1)).toMonoidHom
    ∀ p ∈ P, y * p * y⁻¹ ∈ P ∧ y⁻¹ * p * y ∈ P := by
  intro P
  let t := y * g
  have ht0 : H.map (MulAut.conj (t ^ (0 : Fin 5).1)).toMonoidHom =
      H.map (MulAut.conj (g ^ (0 : Fin 5).1)).toMonoidHom := by
    change H.map (MulAut.conj (t ^ 0)).toMonoidHom = H.map (MulAut.conj (g ^ 0)).toMonoidHom
    rw [pow_zero, pow_zero]
  have ht1 : H.map (MulAut.conj (t ^ (1 : Fin 5).1)).toMonoidHom =
      H.map (MulAut.conj (g ^ (1 : Fin 5).1)).toMonoidHom := by
    change H.map (MulAut.conj (t ^ 1)).toMonoidHom = H.map (MulAut.conj (g ^ 1)).toMonoidHom
    rw [pow_one, pow_one]
    ext z
    constructor
    · rintro ⟨h, hh, rfl⟩
      have hgh : g * h * g⁻¹ ∈ H.map (MulAut.conj g).toMonoidHom := ⟨h, hh, rfl⟩
      have hygh := (hy1 _ hgh).1
      have heq : y * (g * h * g⁻¹) * y⁻¹ = (MulAut.conj t).toMonoidHom h := by
        dsimp [t]; group
      rwa [heq] at hygh
    · intro hz
      obtain ⟨h', hh', hgh'⟩ := (hy1 z hz).2
      refine ⟨h', hh', ?_⟩
      change (y * g) * h' * (y * g)⁻¹ = z
      have h1 : g * h' * g⁻¹ = y⁻¹ * z * y := hgh'
      calc (y * g) * h' * (y * g)⁻¹ = y * (g * h' * g⁻¹) * y⁻¹ := by group
        _ = y * (y⁻¹ * z * y) * y⁻¹ := by rw [h1]
        _ = z := by group
  have ht4 : H.map (MulAut.conj (t ^ (4 : Fin 5).1)).toMonoidHom =
      H.map (MulAut.conj (g ^ (4 : Fin 5).1)).toMonoidHom := by
    have ht_inv : t ^ 4 = g⁻¹ * y⁻¹ := by
      have h1 : t ^ 4 = t⁻¹ := by
        apply mul_left_cancel (a := t); rw [← pow_succ', h5 t, mul_inv_cancel]
      rw [h1]; dsimp [t]; group
    have hg_inv : g ^ 4 = g⁻¹ := by
      apply mul_left_cancel (a := g); rw [← pow_succ', h5 g, mul_inv_cancel]
    change H.map (MulAut.conj (t ^ 4)).toMonoidHom = H.map (MulAut.conj (g ^ 4)).toMonoidHom
    rw [ht_inv, hg_inv]
    ext z
    constructor
    · rintro ⟨h, hh, rfl⟩
      refine ⟨y⁻¹ * h * y, (hy0 h hh).2, ?_⟩
      change g⁻¹ * (y⁻¹ * h * y) * g⁻¹⁻¹ = (g⁻¹ * y⁻¹) * h * (g⁻¹ * y⁻¹)⁻¹
      group
    · rintro ⟨h, hh, rfl⟩
      refine ⟨y * h * y⁻¹, (hy0 h hh).1, ?_⟩
      change (g⁻¹ * y⁻¹) * (y * h * y⁻¹) * (g⁻¹ * y⁻¹)⁻¹ = g⁻¹ * h * g⁻¹⁻¹
      group
  let I₃ : Finset (Fin 5) := {0, 1, 4}
  have hI₃_card : 3 ≤ I₃.card := by decide
  let Pt := ⨆ j : Fin 5, H.map (MulAut.conj (t ^ j.1)).toMonoidHom
  have hPt_eq_P : Pt = P := by
    dsimp only [Pt, P]
    rw [← exponent_five_three_shifts_generate_five h5 H hH t I₃ hI₃_card,
      ← exponent_five_three_shifts_generate_five h5 H hH g I₃ hI₃_card]
    have hmatch : ∀ i ∈ I₃,
        H.map (MulAut.conj (t ^ i.1)).toMonoidHom =
          H.map (MulAut.conj (g ^ i.1)).toMonoidHom := by
      intro i hi
      fin_cases i
      · exact ht0
      · exact ht1
      · simp [I₃] at hi
      · simp [I₃] at hi
      · exact ht4
    exact iSup_congr fun i ↦ iSup_congr fun hi ↦ hmatch i hi
  have hgn : ∀ p ∈ P, g * p * g⁻¹ ∈ P ∧ g⁻¹ * p * g ∈ P := shift_join_conj_mem h5 H g
  have htn : ∀ p ∈ Pt, t * p * t⁻¹ ∈ Pt ∧ t⁻¹ * p * t ∈ Pt := shift_join_conj_mem h5 H t
  rw [hPt_eq_P] at htn
  intro p hp
  have hy_eq : y = t * g⁻¹ := by dsimp [t]; group
  have hyinv_eq : y⁻¹ = g * t⁻¹ := by dsimp [t]; group
  refine ⟨?_, ?_⟩
  · rw [hy_eq, show (t * g⁻¹) * p * (t * g⁻¹)⁻¹ = t * (g⁻¹ * p * g) * t⁻¹ by group]
    exact (htn _ (hgn p hp).2).1
  · rw [hyinv_eq, hy_eq, show (g * t⁻¹) * p * (t * g⁻¹) = g * (t⁻¹ * p * t) * g⁻¹ by group]
    exact (hgn _ (htn p hp).2).1

/-- **Three Shifts of the Adjacent-Pair Residual Generate the Ambient Residual**
(`ThreeShifts.md` §5 eq. (4), `TS302.3`): In any group `M` of exponent dividing `5`, for `z, g : M`,
`D = ⟨z, g⟩`, and `A = ⟨z, g⁻¹ z g⟩`, if `(finiteResidual ↥A).FiniteIndex` holds, then for every
`I : Finset (Fin 5)` with `3 ≤ I.card`,
`(finiteResidual ↥D).map D.subtype = ⨆ i ∈ I, ((finiteResidual ↥A).map A.subtype).map (conj g^i)`.
-/
theorem exponent_five_adjacent_residual_three_shifts {M : Type*} [Group M]
    (h5 : IsExponentFive M) (z g : M)
    (hKA_fi : (finiteResidual ↥(Subgroup.closure ({z, g⁻¹ * z * g} : Set M))).FiniteIndex)
    (I : Finset (Fin 5)) (hI : 3 ≤ I.card) :
    let D := Subgroup.closure ({z, g} : Set M)
    let A := Subgroup.closure ({z, g⁻¹ * z * g} : Set M)
    let KA := (finiteResidual ↥A).map A.subtype
    (finiteResidual ↥D).map D.subtype =
      ⨆ i ∈ I, KA.map (MulAut.conj (g ^ i.1)).toMonoidHom := by
  intro D A KA
  have h5A : IsExponentFive ↥A := fun x ↦ Subtype.ext (h5 x.1)
  have h5D : IsExponentFive ↥D := fun x ↦ Subtype.ext (h5 x.1)
  have hzA : z ∈ A := Subgroup.subset_closure (by simp)
  have hzgA : g⁻¹ * z * g ∈ A := Subgroup.subset_closure (by simp)
  have hzD : z ∈ D := Subgroup.subset_closure (by simp)
  have hgD : g ∈ D := Subgroup.subset_closure (by simp)
  have hA_le_D : A ≤ D := by
    rw [Subgroup.closure_le]
    exact Set.pair_subset_iff.mpr ⟨hzD, D.mul_mem (D.mul_mem (D.inv_mem hgD) hzD) hgD⟩
  have hA_fg : Group.FG ↥A := by
    refine Group.fg_iff.mpr ⟨({⟨z, hzA⟩, ⟨g⁻¹ * z * g, hzgA⟩} : Set ↥A), ?_, by simp⟩
    apply top_unique
    rintro ⟨w, hw⟩ _
    dsimp [A] at hw
    refine Subgroup.closure_induction
      (fun u hu ↦ by
        rcases Set.mem_insert_iff.mp hu with rfl | hu'
        · exact Subgroup.subset_closure (Set.mem_insert (⟨u, hzA⟩ : ↥A) _)
        · obtain rfl := Set.mem_singleton_iff.mp hu'
          exact Subgroup.subset_closure
            (Set.mem_insert_of_mem _ (Set.mem_singleton (⟨g⁻¹ * z * g, hzgA⟩ : ↥A))))
      (Subgroup.one_mem _)
      (fun a b ha hb ih1 ih2 ↦
        show (⟨a, ha⟩ * ⟨b, hb⟩ : ↥A) ∈ _ from Subgroup.mul_mem _ ih1 ih2)
      (fun a ha ih ↦
        show (⟨a, ha⟩⁻¹ : ↥A) ∈ _ from Subgroup.inv_mem _ ih)
      hw
  have _ : Group.FG ↥A := hA_fg
  have _ : (finiteResidual ↥A).FiniteIndex := hKA_fi
  have hKA_sub_perf : ⁅finiteResidual ↥A, finiteResidual ↥A⁆ = finiteResidual ↥A :=
    exponent_five_finiteResidual_perfect h5A
  have hKA_perf : ⁅KA, KA⁆ = KA := by
    dsimp [KA]
    rw [← Subgroup.map_commutator, hKA_sub_perf]
  -- Notice `z` belongs to both `A` and `g A g⁻¹` (`z = g (g⁻¹ z g) g⁻¹`)!
  have hz_norm_KA : ∀ k ∈ KA, z * k * z⁻¹ ∈ KA ∧ z⁻¹ * k * z ∈ KA := by
    rintro _ ⟨k, hk, rfl⟩
    let z_sub : ↥A := ⟨z, hzA⟩
    exact ⟨⟨z_sub * k * z_sub⁻¹,
        (inferInstance : (finiteResidual ↥A).Normal).conj_mem k hk z_sub, rfl⟩,
      ⟨z_sub⁻¹ * k * z_sub,
        (inferInstance : (finiteResidual ↥A).Normal).conj_mem' k hk z_sub, rfl⟩⟩
  have hz_norm_KAg : ∀ k ∈ KA.map (MulAut.conj g).toMonoidHom,
      z * k * z⁻¹ ∈ KA.map (MulAut.conj g).toMonoidHom ∧
        z⁻¹ * k * z ∈ KA.map (MulAut.conj g).toMonoidHom := by
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    let zg_sub : ↥A := ⟨g⁻¹ * z * g, hzgA⟩
    have h1 : zg_sub * k * zg_sub⁻¹ ∈ finiteResidual ↥A :=
      (inferInstance : (finiteResidual ↥A).Normal).conj_mem k hk zg_sub
    have h2 : zg_sub⁻¹ * k * zg_sub ∈ finiteResidual ↥A :=
      (inferInstance : (finiteResidual ↥A).Normal).conj_mem' k hk zg_sub
    refine ⟨⟨_, ⟨_, h1, rfl⟩, ?_⟩, ⟨_, ⟨_, h2, rfl⟩, ?_⟩⟩
    · change g * ((g⁻¹ * z * g) * k.1 * (g⁻¹ * z * g)⁻¹) * g⁻¹ = z * (g * k.1 * g⁻¹) * z⁻¹
      group
    · change g * ((g⁻¹ * z * g)⁻¹ * k.1 * (g⁻¹ * z * g)) * g⁻¹ = z⁻¹ * (g * k.1 * g⁻¹) * z
      group
  let P := ⨆ j : Fin 5, KA.map (MulAut.conj (g ^ j.1)).toMonoidHom
  have hPI_eq : (⨆ i ∈ I, KA.map (MulAut.conj (g ^ i.1)).toMonoidHom) = P :=
    exponent_five_three_shifts_generate_five h5 KA hKA_perf g I hI
  rw [hPI_eq]
  have hz_norm_P := normalizer_of_two_consec_shifts h5 KA hKA_perf g z hz_norm_KA hz_norm_KAg
  have hg_norm_P : ∀ p ∈ P, g * p * g⁻¹ ∈ P ∧ g⁻¹ * p * g ∈ P := shift_join_conj_mem h5 KA g
  have hP_le_D : P ≤ D := by
    refine iSup_le fun j ↦ ?_
    rintro _ ⟨k, hkKA, rfl⟩
    have hkD : k ∈ D := by
      obtain ⟨k₀, _, rfl⟩ := hkKA
      exact hA_le_D k₀.2
    exact D.mul_mem (D.mul_mem (D.pow_mem hgD j.1) hkD) (D.inv_mem (D.pow_mem hgD j.1))
  have hD_norm_P : ∀ d ∈ D, ∀ p ∈ P, d * p * d⁻¹ ∈ P := by
    suffices hboth : ∀ d ∈ D, (∀ p ∈ P, d * p * d⁻¹ ∈ P) ∧ (∀ p ∈ P, d⁻¹ * p * d ∈ P) from
      fun d hd ↦ (hboth d hd).1
    intro d hd
    dsimp [D] at hd
    refine Subgroup.closure_induction
      (fun u hu ↦ by
        rcases Set.mem_insert_iff.mp hu with rfl | hu'
        · exact ⟨fun p hp ↦ (hz_norm_P p hp).1, fun p hp ↦ (hz_norm_P p hp).2⟩
        · obtain rfl := Set.mem_singleton_iff.mp hu'
          exact ⟨fun p hp ↦ (hg_norm_P p hp).1, fun p hp ↦ (hg_norm_P p hp).2⟩)
      ⟨fun _ hp ↦ by simpa using hp, fun _ hp ↦ by simpa using hp⟩
      (fun a b _ _ iha ihb ↦
        ⟨fun p hp ↦ by
          rw [show (a * b) * p * (a * b)⁻¹ = a * (b * p * b⁻¹) * a⁻¹ by group]
          exact iha.1 _ (ihb.1 p hp),
         fun p hp ↦ by
          rw [show (a * b)⁻¹ * p * (a * b) = b⁻¹ * (a⁻¹ * p * a) * b by group]
          exact ihb.2 _ (iha.2 p hp)⟩)
      (fun a _ iha ↦
        ⟨fun p hp ↦ by simpa only [inv_inv] using iha.2 p hp,
         fun p hp ↦ by simpa only [inv_inv] using iha.1 p hp⟩)
      hd
  -- `KA ≤ (finiteResidual ↥D).map D.subtype`, so `P ≤ (finiteResidual ↥D).map D.subtype`:
  let KD := (finiteResidual ↥D).map D.subtype
  have hKA_le_KD : KA ≤ KD := by
    rintro _ ⟨k, hk, rfl⟩
    refine ⟨⟨k.1, hA_le_D k.2⟩, ?_, rfl⟩
    apply Subgroup.mem_sInf.mpr
    rintro N ⟨hN_norm, hN_fi⟩
    let inc : ↥A →* ↥D := Subgroup.inclusion hA_le_D
    let N_A : Subgroup ↥A := N.comap inc
    have hNA_norm : N_A.Normal := hN_norm.comap inc
    have _ : N.FiniteIndex := hN_fi
    have hNA_fi : N_A.FiniteIndex := inferInstanceAs (N.comap inc).FiniteIndex
    exact Subgroup.mem_sInf.mp hk N_A ⟨hNA_norm, hNA_fi⟩
  have hP_le_KD : P ≤ KD := by
    refine iSup_le fun j ↦ ?_
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨kD, hkD, rfl⟩ := hKA_le_KD hk
    let gjD : ↥D := ⟨g ^ j.1, D.pow_mem hgD j.1⟩
    exact ⟨gjD * kD * gjD⁻¹, (inferInstance : (finiteResidual ↥D).Normal).conj_mem kD hkD gjD, rfl⟩
  refine le_antisymm ?_ hP_le_KD
  -- Conversely, in `↥D ⧸ PD`, the adjacent pair `(π z, π (g⁻¹ z g))` is finite, so `↥D ⧸ PD` is
  -- finite:
  let PD : Subgroup ↥D := P.subgroupOf D
  have hPD_norm : PD.Normal := ⟨fun p hp d ↦ hD_norm_P d.1 d.2 p.1 hp⟩
  let QD := ↥D ⧸ PD
  let πD : ↥D →* QD := QuotientGroup.mk' PD
  have h5QD : IsExponentFive QD := by
    intro q; obtain ⟨d, rfl⟩ := QuotientGroup.mk'_surjective PD q
    rw [← map_pow, h5D d, map_one]
  let inc : ↥A →* ↥D := Subgroup.inclusion hA_le_D
  let φ : ↥A →* QD := πD.comp inc
  have hKA_le_ker : finiteResidual ↥A ≤ φ.ker := by
    intro k hk
    rw [MonoidHom.mem_ker]
    change πD (inc k) = 1
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    change k.1 ∈ P
    have hk0 : k.1 ∈ KA.map (MulAut.conj (g ^ (0 : Fin 5).1)).toMonoidHom :=
      ⟨k.1, ⟨k, hk, rfl⟩, by change g ^ 0 * k.1 * (g ^ 0)⁻¹ = k.1; rw [pow_zero]; group⟩
    exact le_iSup (fun j : Fin 5 ↦ KA.map (MulAut.conj (g ^ j.1)).toMonoidHom) 0 hk0
  have _ : φ.ker.FiniteIndex := @Subgroup.finiteIndex_of_le _ _ _ _ hKA_fi hKA_le_ker
  have hquotA_fin : Finite (↥A ⧸ φ.ker) := Subgroup.finiteIndex_iff_finite_quotient.mp inferInstance
  have hrange_fin : Finite ↥φ.range :=
    Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange φ).toEquiv
  let zD : ↥D := ⟨z, hzD⟩
  let gD : ↥D := ⟨g, hgD⟩
  have hcl_A : Subgroup.closure ({πD zD, (πD gD)⁻¹ * (πD zD) * πD gD} : Set QD) ≤ φ.range := by
    rw [Subgroup.closure_le]
    refine Set.pair_subset_iff.mpr ⟨⟨⟨z, hzA⟩, rfl⟩, ⟨⟨g⁻¹ * z * g, hzgA⟩, ?_⟩⟩
    change πD ⟨g⁻¹ * z * g, _⟩ = (πD gD)⁻¹ * πD zD * πD gD
    rw [← map_inv, ← map_mul, ← map_mul]; rfl
  have hadj_fin : Finite ↥(Subgroup.closure ({πD zD, (πD gD)⁻¹ * (πD zD) * πD gD} : Set QD)) :=
    Finite.of_injective _ (Subgroup.inclusion_injective hcl_A)
  have hpair_fin : Finite ↥(Subgroup.closure ({πD zD, πD gD} : Set QD)) :=
    (exponent_five_adjacent_finite_iff h5QD (πD zD) (πD gD)).mp hadj_fin
  have htop_QD : Subgroup.closure ({πD zD, πD gD} : Set QD) = ⊤ := by
    apply top_unique
    intro q _
    obtain ⟨⟨w, hw⟩, rfl⟩ := QuotientGroup.mk'_surjective PD q
    change πD ⟨w, hw⟩ ∈ _
    dsimp [D] at hw
    refine Subgroup.closure_induction
      (fun u hu ↦ by
        rcases Set.mem_insert_iff.mp hu with rfl | hu'
        · exact Subgroup.subset_closure (Set.mem_insert (πD zD) _)
        · obtain rfl := Set.mem_singleton_iff.mp hu'
          exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton (πD gD))))
      (by rw [show (⟨1, D.one_mem⟩ : ↥D) = 1 from rfl, map_one]; exact Subgroup.one_mem _)
      (fun a b ha hb iha ihb ↦ by
        change πD (⟨a, ha⟩ * ⟨b, hb⟩) ∈ _
        rw [map_mul]; exact Subgroup.mul_mem _ iha ihb)
      (fun a ha iha ↦ by
        change πD (⟨a, ha⟩⁻¹) ∈ _
        rw [map_inv]; exact Subgroup.inv_mem _ iha)
      hw
  have hQD_fin : Finite QD :=
    Finite.of_equiv _ (htop_QD ▸ Subgroup.topEquiv).toEquiv
  have hPD_fi : PD.FiniteIndex := Subgroup.finiteIndex_iff_finite_quotient.mpr hQD_fin
  rintro _ ⟨k, hk, rfl⟩
  have hkPD : k ∈ PD := Subgroup.mem_sInf.mp hk PD ⟨hPD_norm, hPD_fi⟩
  exact hkPD

/-- **Iterated Shift-Commutator Perfectness and Three-Shift Generation** (`ThreeShifts.md` §6,
`TS302.3`): In any group `G` of exponent dividing `5`, if `H ≤ G` is perfect (`⁅H, H⁆ = H`), then
for every `n : ℕ` and every `I : Finset (Fin 5)` with `3 ≤ I.card`, `H[n] = iteratedShiftComm g n H`
is perfect and `⨆ i ∈ I, (g ^ i.1) H[n] (g ^ i.1)⁻¹ = ⨆ j : Fin 5, (g ^ j.1) H (g ^ j.1)⁻¹`. -/
theorem exponent_five_iterated_shift_comm_three_shifts {G : Type*} [Group G]
    (h5 : IsExponentFive G) (H : Subgroup G) (hH : ⁅H, H⁆ = H) (g : G) (n : ℕ)
    (I : Finset (Fin 5)) (hI : 3 ≤ I.card) :
    let Hn := iteratedShiftComm g n H
    ⁅Hn, Hn⁆ = Hn ∧
      (⨆ i ∈ I, Hn.map (MulAut.conj (g ^ i.1)).toMonoidHom) =
        (⨆ j : Fin 5, H.map (MulAut.conj (g ^ j.1)).toMonoidHom) := by
  -- Single-step helper: for any perfect `K`, `C = ⁅K, g K g⁻¹⁆` is perfect and generates the same
  -- 5-shift join as `K`:
  have one_step : ∀ (K : Subgroup G), ⁅K, K⁆ = K →
      let C := ⁅K, K.map (MulAut.conj g).toMonoidHom⁆
      ⁅C, C⁆ = C ∧
        (⨆ j : Fin 5, C.map (MulAut.conj (g ^ j.1)).toMonoidHom) =
          (⨆ j : Fin 5, K.map (MulAut.conj (g ^ j.1)).toMonoidHom) := by
    intro K hK C
    have hKg_perf : ⁅K.map (MulAut.conj g).toMonoidHom, K.map (MulAut.conj g).toMonoidHom⁆ =
        K.map (MulAut.conj g).toMonoidHom := by
      rw [← Subgroup.map_commutator, hK]
    have hC_perf : ⁅C, C⁆ = C :=
      exponent_five_perfect_commutator_perfect h5 K (K.map (MulAut.conj g).toMonoidHom) hK hKg_perf
    refine ⟨hC_perf, ?_⟩
    let PK := ⨆ j : Fin 5, K.map (MulAut.conj (g ^ j.1)).toMonoidHom
    let PC := ⨆ j : Fin 5, C.map (MulAut.conj (g ^ j.1)).toMonoidHom
    have hC_le_PK : C ≤ PK := by
      dsimp [C]
      rw [Subgroup.commutator_def, Subgroup.closure_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      have ha0 : a ∈ K.map (MulAut.conj (g ^ (0 : Fin 5).1)).toMonoidHom :=
        ⟨a, ha, by change g ^ 0 * a * (g ^ 0)⁻¹ = a; rw [pow_zero]; group⟩
      have hb1 : b ∈ K.map (MulAut.conj (g ^ (1 : Fin 5).1)).toMonoidHom := by
        simpa [pow_one] using hb
      have haPK : a ∈ PK :=
        le_iSup (fun j : Fin 5 ↦ K.map (MulAut.conj (g ^ j.1)).toMonoidHom) 0 ha0
      have hbPK : b ∈ PK :=
        le_iSup (fun j : Fin 5 ↦ K.map (MulAut.conj (g ^ j.1)).toMonoidHom) 1 hb1
      rw [commutatorElement_def]
      exact PK.mul_mem (PK.mul_mem (PK.mul_mem haPK hbPK) (PK.inv_mem haPK)) (PK.inv_mem hbPK)
    have hg_PK : ∀ p ∈ PK, g * p * g⁻¹ ∈ PK ∧ g⁻¹ * p * g ∈ PK := shift_join_conj_mem h5 K g
    have hPC_le_PK : PC ≤ PK := by
      refine iSup_le fun j ↦ ?_
      rintro _ ⟨c, hc, rfl⟩
      have hcPK : c ∈ PK := hC_le_PK hc
      have hpow_PK : ∀ m : ℕ, ∀ p ∈ PK, g ^ m * p * (g ^ m)⁻¹ ∈ PK := by
        intro m
        induction m with
        | zero => intro p hp; simpa using hp
        | succ m ihm =>
          intro p hp
          rw [pow_succ', show (g * g ^ m) * p * (g * g ^ m)⁻¹ =
            g * (g ^ m * p * (g ^ m)⁻¹) * g⁻¹ by group]
          exact (hg_PK _ (ihm p hp)).1
      exact hpow_PK j.1 c hcPK
    refine le_antisymm hPC_le_PK ?_
    -- `g K g⁻¹` normalizes both `C = ⁅K, g K g⁻¹⁆` and `g C g⁻¹ = ⁅g K g⁻¹, g² K g⁻²⁆`:
    let Kg := K.map (MulAut.conj g).toMonoidHom
    have hKg_norm_C : ∀ y ∈ Kg, ∀ c ∈ C, y * c * y⁻¹ ∈ C ∧ y⁻¹ * c * y ∈ C :=
      fun y hy c hc ↦
        ⟨comm_normal_in_right K Kg y hy hc,
          by simpa only [inv_inv] using comm_normal_in_right K Kg y⁻¹ (Kg.inv_mem hy) hc⟩
    have hCg_eq : C.map (MulAut.conj g).toMonoidHom = ⁅Kg, Kg.map (MulAut.conj g).toMonoidHom⁆ :=
      Subgroup.map_commutator K Kg (MulAut.conj g).toMonoidHom
    have hKg_norm_Cg : ∀ y ∈ Kg, ∀ c ∈ C.map (MulAut.conj g).toMonoidHom,
        y * c * y⁻¹ ∈ C.map (MulAut.conj g).toMonoidHom ∧
          y⁻¹ * c * y ∈ C.map (MulAut.conj g).toMonoidHom := by
      intro y hy c hc
      rw [hCg_eq] at hc ⊢
      exact ⟨comm_normal_in_left Kg (Kg.map (MulAut.conj g).toMonoidHom) y hy hc,
        by simpa only [inv_inv] using
          comm_normal_in_left Kg (Kg.map (MulAut.conj g).toMonoidHom) y⁻¹ (Kg.inv_mem hy) hc⟩
    have hKg_norm_PC : ∀ y ∈ Kg, ∀ p ∈ PC, y * p * y⁻¹ ∈ PC ∧ y⁻¹ * p * y ∈ PC :=
      fun y hy ↦ normalizer_of_two_consec_shifts h5 C hC_perf g y
        (hKg_norm_C y hy) (hKg_norm_Cg y hy)
    have hg_PC : ∀ p ∈ PC, g * p * g⁻¹ ∈ PC ∧ g⁻¹ * p * g ∈ PC := shift_join_conj_mem h5 C g
    -- Therefore `PC` is normalized by `g` AND by `g ^ j * K * (g ^ j)⁻¹` for all `j : Fin 5`!
    let N_PC : Subgroup G :=
      { carrier := {u : G | (∀ p ∈ PC, u * p * u⁻¹ ∈ PC) ∧ (∀ p ∈ PC, u⁻¹ * p * u ∈ PC)}
        one_mem' := ⟨fun _ hp ↦ by simpa using hp, fun _ hp ↦ by simpa using hp⟩
        mul_mem' := fun {a b} ha hb ↦
          ⟨fun p hp ↦ by
            rw [show (a * b) * p * (a * b)⁻¹ = a * (b * p * b⁻¹) * a⁻¹ by group]
            exact ha.1 _ (hb.1 p hp),
           fun p hp ↦ by
            rw [show (a * b)⁻¹ * p * (a * b) = b⁻¹ * (a⁻¹ * p * a) * b by group]
            exact hb.2 _ (ha.2 p hp)⟩
        inv_mem' := fun {a} ha ↦
          ⟨fun p hp ↦ by simpa only [inv_inv] using ha.2 p hp,
           fun p hp ↦ by simpa only [inv_inv] using ha.1 p hp⟩ }
    have hg_NPC : g ∈ N_PC := ⟨fun p hp ↦ (hg_PC p hp).1, fun p hp ↦ (hg_PC p hp).2⟩
    have hK_NPC : K ≤ N_PC := by
      intro k hk
      have hkg : g * k * g⁻¹ ∈ Kg := ⟨k, hk, rfl⟩
      have hkg_NPC : g * k * g⁻¹ ∈ N_PC :=
        ⟨fun p hp ↦ (hKg_norm_PC _ hkg p hp).1, fun p hp ↦ (hKg_norm_PC _ hkg p hp).2⟩
      have heq : g⁻¹ * (g * k * g⁻¹) * g = k := by group
      exact heq ▸ N_PC.mul_mem (N_PC.mul_mem (N_PC.inv_mem hg_NPC) hkg_NPC) hg_NPC
    have hPK_NPC : PK ≤ N_PC := by
      refine iSup_le fun j ↦ ?_
      rintro _ ⟨k, hk, rfl⟩
      exact N_PC.mul_mem (N_PC.mul_mem (N_PC.pow_mem hg_NPC j.1) (hK_NPC hk))
        (N_PC.inv_mem (N_PC.pow_mem hg_NPC j.1))
    have hPC_NPC : PC ≤ N_PC := hPC_le_PK.trans hPK_NPC
    -- Pass to `Q_PC := ↥N_PC ⧸ (PC.subgroupOf N_PC)`: image of `K` commutes with `ḡ K̄ ḡ⁻¹` and
    -- is perfect, hence class `≤ 2` and perfect, hence trivial (`K ≤ PC`), so `PK ≤ PC`!
    let PC₀ : Subgroup ↥N_PC := PC.subgroupOf N_PC
    have _ : PC₀.Normal := ⟨fun p hp n ↦ n.2.1 p.1 hp⟩
    let Q₀ := ↥N_PC ⧸ PC₀
    let π₀ : ↥N_PC →* Q₀ := QuotientGroup.mk' PC₀
    have h5Q₀ : IsExponentFive Q₀ := by
      intro q; obtain ⟨n, rfl⟩ := QuotientGroup.mk'_surjective PC₀ q
      rw [← map_pow, show n ^ 5 = 1 from Subtype.ext (h5 n.1), map_one]
    let g₀ : Q₀ := π₀ ⟨g, hg_NPC⟩
    let KN : Subgroup ↥N_PC := K.subgroupOf N_PC
    let KQ : Subgroup Q₀ := KN.map π₀
    have hKN_map : KN.map N_PC.subtype = K := Subgroup.map_subgroupOf_eq_of_le hK_NPC
    have hKN_perf : ⁅KN, KN⁆ = KN := by
      apply Subgroup.map_subtype_inj.mp
      rw [Subgroup.map_commutator, hKN_map, hK]
    have hKQ_perf : ⁅KQ, KQ⁆ = KQ := by
      dsimp [KQ]; rw [← Subgroup.map_commutator, hKN_perf]
    have hadj_KQ : ∀ a ∈ KQ, ∀ b ∈ KQ, Commute a ((g₀⁻¹)⁻¹ * b * g₀⁻¹) := by
      rintro _ ⟨⟨a, haN⟩, haK, rfl⟩ _ ⟨⟨b, hbN⟩, hbK, rfl⟩
      have hgb : g * b * g⁻¹ ∈ Kg := ⟨b, hbK, rfl⟩
      have hcC : ⁅a, g * b * g⁻¹⁆ ∈ C := Subgroup.commutator_mem_commutator haK hgb
      have hcPC : ⁅a, g * b * g⁻¹⁆ ∈ PC :=
        le_iSup (fun j : Fin 5 ↦ C.map (MulAut.conj (g ^ j.1)).toMonoidHom) 0
          ⟨⁅a, g * b * g⁻¹⁆, hcC, by
            change g ^ 0 * ⁅a, g * b * g⁻¹⁆ * (g ^ 0)⁻¹ = _; rw [pow_zero]; group⟩
      let aN : ↥N_PC := ⟨a, haN⟩
      let gN : ↥N_PC := ⟨g, hg_NPC⟩
      let bN : ↥N_PC := ⟨b, hbN⟩
      let gbN : ↥N_PC := gN * bN * gN⁻¹
      have hπ_gb : π₀ gbN = (g₀⁻¹)⁻¹ * π₀ bN * g₀⁻¹ := by
        dsimp [gbN, g₀]; rw [inv_inv, map_mul, map_mul, map_inv]
      have hcomm1 : π₀ ⁅aN, gbN⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hcPC
      rw [map_commutatorElement, hπ_gb] at hcomm1
      change π₀ aN * ((g₀⁻¹)⁻¹ * π₀ bN * g₀⁻¹) =
        ((g₀⁻¹)⁻¹ * π₀ bN * g₀⁻¹) * π₀ aN
      have h1 := congrArg (fun z ↦ z * ((g₀⁻¹)⁻¹ * π₀ bN * g₀⁻¹) * π₀ aN) hcomm1
      dsimp [commutatorElement_def] at h1
      simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one, one_mul] using h1
    have h2e : ∀ x y : ↥KQ, Commute x ⁅x, y⁆ := fun x y ↦
      Subtype.ext (commuting_translate_two_engel h5Q₀ KQ g₀⁻¹ hadj_KQ x.1 x.2 y.1 y.2)
    have h5KQ : IsExponentFive ↥KQ := fun x ↦ Subtype.ext (h5Q₀ x.1)
    have hc2 : ∀ x y z : ↥KQ, ⁅⁅x, y⁆, z⁆ = 1 := two_engel_class_two_of_exp_five h5KQ h2e
    have hKQ_top_perf : ⁅(⊤ : Subgroup ↥KQ), (⊤ : Subgroup ↥KQ)⁆ = ⊤ := by
      have hmt : (⊤ : Subgroup ↥KQ).map KQ.subtype = KQ := by ext x; simp
      apply Subgroup.map_subtype_inj.mp
      rw [Subgroup.map_commutator, hmt, hKQ_perf]
    have hKQ_ab : ∀ x y : ↥KQ, ⁅x, y⁆ = 1 := by
      intro x y
      have hx : x ∈ (⊤ : Subgroup ↥KQ) := trivial
      rw [← hKQ_top_perf, Subgroup.commutator_def] at hx
      refine Subgroup.closure_induction
        (fun _ ⟨u, _, v, _, heq⟩ ↦ by subst heq; exact hc2 u v y)
        (by simp [commutatorElement_def])
        (fun u v _ _ ihu ihv ↦ by
          have hm : ⁅u * v, y⁆ = (u * ⁅v, y⁆ * u⁻¹) * ⁅u, y⁆ := by
            simp only [commutatorElement_def]; group
          rw [hm, ihv, ihu]; group)
        (fun u _ ihu ↦ by
          have hi : ⁅u⁻¹, y⁆ = u⁻¹ * ⁅u, y⁆⁻¹ * u := by
            simp only [commutatorElement_def]; group
          rw [hi, ihu]; group)
        hx
    have hKQ_bot : KQ = ⊥ := by
      rw [← hKQ_perf, eq_bot_iff, Subgroup.commutator_def, Subgroup.closure_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact Subgroup.mem_bot.mpr (congrArg Subtype.val (hKQ_ab ⟨x, hx⟩ ⟨y, hy⟩))
    have hK_le_PC : K ≤ PC := by
      intro k hk
      let kN : ↥N_PC := ⟨k, hK_NPC hk⟩
      have hm : π₀ kN ∈ KQ := ⟨kN, hk, rfl⟩
      rw [hKQ_bot, Subgroup.mem_bot] at hm
      exact (QuotientGroup.eq_one_iff kN).mp hm
    refine iSup_le fun j ↦ ?_
    rintro _ ⟨k, hk, rfl⟩
    have hkPC : k ∈ PC := hK_le_PC hk
    have hpow_PC : ∀ m : ℕ, ∀ p ∈ PC, g ^ m * p * (g ^ m)⁻¹ ∈ PC := by
      intro m
      induction m with
      | zero => intro p hp; simpa using hp
      | succ m ihm =>
        intro p hp
        rw [pow_succ', show (g * g ^ m) * p * (g * g ^ m)⁻¹ =
          g * (g ^ m * p * (g ^ m)⁻¹) * g⁻¹ by group]
        exact (hg_PC _ (ihm p hp)).1
    exact hpow_PC j.1 k hkPC
  -- Induct on `n : ℕ`:
  suffices hall : ⁅iteratedShiftComm g n H, iteratedShiftComm g n H⁆ = iteratedShiftComm g n H ∧
      (⨆ j : Fin 5, (iteratedShiftComm g n H).map (MulAut.conj (g ^ j.1)).toMonoidHom) =
        (⨆ j : Fin 5, H.map (MulAut.conj (g ^ j.1)).toMonoidHom) by
    refine ⟨hall.1, ?_⟩
    rw [exponent_five_three_shifts_generate_five h5 (iteratedShiftComm g n H) hall.1 g I hI,
      hall.2]
  induction n with
  | zero => exact ⟨hH, rfl⟩
  | succ m ihm =>
    obtain ⟨hpm, hjoinm⟩ := ihm
    obtain ⟨hp_next, hjoin_next⟩ := one_step (iteratedShiftComm g m H) hpm
    exact ⟨hp_next, hjoin_next.trans hjoinm⟩

end ThreeShifts

/-! ## Section 4: B. H. Neumann's Infinite-Index Coset Theorem & Involution Projection -/

section NeumannAndInvolution

private lemma neumann_cosets_aux :
    ∀ (m : ℕ) {H : Type*} [Group H] [DecidableEq (Subgroup H)]
      (k : ℕ) (g : Fin k → H) (D : Fin k → Subgroup H)
      (S : Finset (Subgroup H)),
      S.card ≤ m →
      (∀ i : Fin k, D i ∈ S) →
      (⋃ i : Fin k, (fun x ↦ g i * x) '' (D i : Set H)) = Set.univ →
      ∃ i : Fin k, (D i).FiniteIndex := by
  intro m
  induction m with
  | zero =>
    intro H _ _ k g D S hScard hDin huniv
    have hSempty : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hScard)
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have h1 : (1 : H) ∈ (Set.univ : Set H) := trivial
      rw [← huniv, Set.mem_iUnion] at h1
      obtain ⟨i, _⟩ := h1
      exact Fin.elim0 i
    · have hm := hDin ⟨0, hkpos⟩
      rw [hSempty] at hm
      exact (Finset.notMem_empty _ hm).elim
  | succ m ih =>
    intro H _ _ k g D S hScard hDin huniv
    by_contra hnone_ex
    have hnone : ∀ i : Fin k, ¬ (D i).FiniteIndex := fun i hfi ↦ hnone_ex ⟨i, hfi⟩
    rcases Finset.eq_empty_or_nonempty S with rfl | ⟨D₀, hD₀S⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · have h1 : (1 : H) ∈ (Set.univ : Set H) := trivial
        rw [← huniv, Set.mem_iUnion] at h1
        obtain ⟨i, _⟩ := h1
        exact Fin.elim0 i
      · exact Finset.notMem_empty _ (hDin ⟨0, hkpos⟩)
    have hcard_erase : (S.erase D₀).card ≤ m := by
      have hlt : (S.erase D₀).card < S.card := Finset.card_erase_lt_of_mem hD₀S
      omega
    by_cases hex_D₀ : ∃ i : Fin k, D i = D₀
    · obtain ⟨i₀, hi₀⟩ := hex_D₀
      have hD₀_inf : ¬ D₀.FiniteIndex := hi₀ ▸ hnone i₀
      have hquot_inf : Infinite (H ⧸ D₀) := by
        rw [Subgroup.finiteIndex_iff_finite_quotient, not_finite_iff_infinite] at hD₀_inf
        exact hD₀_inf
      let _ : Infinite (H ⧸ D₀) := hquot_inf
      let _ : DecidableEq (H ⧸ D₀) := Classical.decEq _
      let usedCosets : Finset (H ⧸ D₀) :=
        Finset.univ.image (fun i : Fin k ↦ ((g i : H) : H ⧸ D₀))
      obtain ⟨q₀, hq₀_not⟩ := Infinite.exists_notMem_finset usedCosets
      obtain ⟨x₀, rfl⟩ := QuotientGroup.mk_surjective q₀
      have hx₀_miss : ∀ i : Fin k, D i = D₀ →
          ∀ d₁ ∈ D₀, ∀ d₂ ∈ D i, x₀ * d₁ ≠ g i * d₂ := by
        intro i hi d₁ hd₁ d₂ hd₂ heq
        apply hq₀_not
        refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
        rw [QuotientGroup.eq]
        have hrel : (g i)⁻¹ * x₀ = d₂ * d₁⁻¹ := by
          calc (g i)⁻¹ * x₀ = (g i)⁻¹ * (x₀ * d₁) * d₁⁻¹ := by group
            _ = (g i)⁻¹ * (g i * d₂) * d₁⁻¹ := by rw [heq]
            _ = d₂ * d₁⁻¹ := by group
        rw [hrel]
        rw [hi] at hd₂
        exact D₀.mul_mem hd₂ (D₀.inv_mem hd₁)
      -- Intersect `x₀ • D₀` with `{g i • D i | D i ≠ D₀}` and pull back to `↥D₀`:
      let hitPred : Fin k → Prop := fun i ↦
        D i ≠ D₀ ∧ ∃ d ∈ D₀, x₀ * d ∈ (fun x ↦ g i * x) '' (D i : Set H)
      let _ : DecidablePred hitPred := Classical.decPred hitPred
      let Jset : Finset (Fin k) := Finset.univ.filter hitPred
      let k' := Fintype.card ↥Jset
      let eJ : Fin k' ≃ ↥Jset := (Fintype.equivFin ↥Jset).symm
      have hhit_witness : ∀ j : Fin k',
          ∃ d ∈ D₀, x₀ * d ∈ (fun x ↦ g (eJ j).1 * x) '' (D (eJ j).1 : Set H) :=
        fun j ↦ ((Finset.mem_filter.mp (eJ j).2).2).2
      choose d₀ hd₀_mem hd₀_hit using hhit_witness
      let g' : Fin k' → ↥D₀ := fun j ↦ ⟨d₀ j, hd₀_mem j⟩
      let D' : Fin k' → Subgroup ↥D₀ := fun j ↦ (D (eJ j).1).subgroupOf D₀
      let _ : DecidableEq (Subgroup ↥D₀) := Classical.decEq _
      let S' : Finset (Subgroup ↥D₀) :=
        (S.erase D₀).image (fun K ↦ K.subgroupOf D₀)
      have hS'_card : S'.card ≤ m := Finset.card_image_le.trans hcard_erase
      have hD'_in : ∀ j : Fin k', D' j ∈ S' := by
        intro j
        refine Finset.mem_image.mpr ⟨D (eJ j).1, ?_, rfl⟩
        exact Finset.mem_erase.mpr ⟨((Finset.mem_filter.mp (eJ j).2).2).1, hDin (eJ j).1⟩
      have huniv' : (⋃ j : Fin k', (fun u ↦ g' j * u) '' (D' j : Set ↥D₀)) = Set.univ := by
        ext ⟨d, hd⟩
        simp only [Set.mem_univ, iff_true, Set.mem_iUnion]
        have hx₀d : x₀ * d ∈ (Set.univ : Set H) := trivial
        rw [← huniv, Set.mem_iUnion] at hx₀d
        obtain ⟨i, y, hyDi, hy_eq⟩ := hx₀d
        have hne : D i ≠ D₀ := fun hEq ↦ hx₀_miss i hEq d hd y hyDi hy_eq.symm
        have hiJ : i ∈ Jset :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne, d, hd, y, hyDi, hy_eq⟩
        let j : Fin k' := eJ.symm ⟨i, hiJ⟩
        have heJj : (eJ j).1 = i := by simp [j]
        obtain ⟨y₀, hy₀, hy₀_eq⟩ := hd₀_hit j
        rw [heJj] at hy₀ hy₀_eq
        refine ⟨j, ⟨(d₀ j)⁻¹ * d, D₀.mul_mem (D₀.inv_mem (hd₀_mem j)) hd⟩, ?_, ?_⟩
        · change (d₀ j)⁻¹ * d ∈ D (eJ j).1
          rw [heJj]
          have hquot : (d₀ j)⁻¹ * d = y₀⁻¹ * y := by
            have h1 : g i * y₀ = x₀ * d₀ j := hy₀_eq
            have h2 : g i * y = x₀ * d := hy_eq
            calc (d₀ j)⁻¹ * d = (x₀ * d₀ j)⁻¹ * (x₀ * d) := by group
              _ = (g i * y₀)⁻¹ * (g i * y) := by rw [← h1, ← h2]
              _ = y₀⁻¹ * y := by group
          rw [hquot]
          exact (D i).mul_mem ((D i).inv_mem hy₀) hyDi
        · apply Subtype.ext
          change d₀ j * ((d₀ j)⁻¹ * d) = d
          group
      obtain ⟨j_star, hj_fi⟩ := ih k' g' D' S' hS'_card hD'_in huniv'
      let i_star : Fin k := (eJ j_star).1
      have hi_star_ne : D i_star ≠ D₀ := ((Finset.mem_filter.mp (eJ j_star).2).2).1
      have hquotD₀_fin : Finite (↥D₀ ⧸ (D i_star).subgroupOf D₀) :=
        Subgroup.finiteIndex_iff_finite_quotient.mp hj_fi
      let _ : Fintype (↥D₀ ⧸ (D i_star).subgroupOf D₀) := Fintype.ofFinite _
      have hrep : ∀ q : ↥D₀ ⧸ (D i_star).subgroupOf D₀, ∃ r : ↥D₀, ((r : ↥D₀) : ↥D₀ ⧸ _) = q :=
        QuotientGroup.mk_surjective
      choose rep hrep_eq using hrep
      let _ : DecidableEq ↥D₀ := Classical.decEq _
      let Rfin : Finset ↥D₀ := Finset.univ.image rep
      have hD₀_cov : ∀ d ∈ D₀, ∃ r ∈ Rfin, d ∈ (fun x ↦ r.1 * x) '' (D i_star : Set H) := by
        intro d hd
        let d_sub : ↥D₀ := ⟨d, hd⟩
        let q : ↥D₀ ⧸ (D i_star).subgroupOf D₀ := (d_sub : ↥D₀ ⧸ _)
        have hq : ((rep q : ↥D₀) : ↥D₀ ⧸ (D i_star).subgroupOf D₀) = (d_sub : ↥D₀ ⧸ _) :=
          hrep_eq q
        rw [QuotientGroup.eq] at hq
        refine ⟨rep q, Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩,
          (rep q).1⁻¹ * d, hq, ?_⟩
        dsimp; group
      -- Replace every `D i = D₀` coset by `|Rfin|` cosets of `D i_star` (`∈ S.erase D₀`):
      let KeepSet : Finset (Fin k) := Finset.univ.filter (fun i ↦ D i ≠ D₀)
      let DropSet : Finset (Fin k) := Finset.univ.filter (fun i ↦ D i = D₀)
      let Idx := ↥KeepSet ⊕ (↥DropSet × ↥Rfin)
      let k₂ := Fintype.card Idx
      let eIdx : Fin k₂ ≃ Idx := (Fintype.equivFin Idx).symm
      let g₂ : Fin k₂ → H := fun l ↦
        match eIdx l with
        | Sum.inl i => g i.1
        | Sum.inr (i, r) => g i.1 * r.1.1
      let D₂ : Fin k₂ → Subgroup H := fun l ↦
        match eIdx l with
        | Sum.inl i => D i.1
        | Sum.inr _ => D i_star
      have hD₂_in : ∀ l : Fin k₂, D₂ l ∈ S.erase D₀ := by
        intro l
        dsimp [D₂]
        cases hx : eIdx l with
        | inl i =>
          exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp i.2).2, hDin i.1⟩
        | inr p =>
          exact Finset.mem_erase.mpr ⟨hi_star_ne, hDin i_star⟩
      have huniv₂ : (⋃ l : Fin k₂, (fun x ↦ g₂ l * x) '' (D₂ l : Set H)) = Set.univ := by
        ext x
        simp only [Set.mem_univ, iff_true, Set.mem_iUnion]
        have hx_mem : x ∈ (Set.univ : Set H) := trivial
        rw [← huniv, Set.mem_iUnion] at hx_mem
        obtain ⟨i, d, hdDi, hxeq⟩ := hx_mem
        by_cases hiEq : D i = D₀
        · have hdD₀ : d ∈ D₀ := hiEq ▸ hdDi
          obtain ⟨r, hrR, y, hyDi, hd_eq⟩ := hD₀_cov d hdD₀
          let idx : Idx := Sum.inr (⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiEq⟩⟩, ⟨r, hrR⟩)
          let l : Fin k₂ := eIdx.symm idx
          refine ⟨l, y, ?_, ?_⟩
          · dsimp [D₂, l]; rw [Equiv.apply_symm_apply]; exact hyDi
          · dsimp [g₂, l]; rw [Equiv.apply_symm_apply]; dsimp [idx]
            rw [← hxeq, ← hd_eq]; group
        · let idx : Idx := Sum.inl ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiEq⟩⟩
          let l : Fin k₂ := eIdx.symm idx
          refine ⟨l, d, ?_, ?_⟩
          · dsimp [D₂, l]; rw [Equiv.apply_symm_apply]; exact hdDi
          · dsimp [g₂, l]; rw [Equiv.apply_symm_apply]; exact hxeq
      obtain ⟨l_fin, hl_fi⟩ := ih k₂ g₂ D₂ (S.erase D₀) hcard_erase hD₂_in huniv₂
      dsimp [D₂] at hl_fi
      cases hx : eIdx l_fin with
      | inl i => rw [hx] at hl_fi; exact hnone i.1 hl_fi
      | inr _ => rw [hx] at hl_fi; exact hnone i_star hl_fi
    · have hex_D₀' : ∀ i : Fin k, D i ≠ D₀ := fun i h ↦ hex_D₀ ⟨i, h⟩
      have hDin_erase : ∀ i : Fin k, D i ∈ S.erase D₀ :=
        fun i ↦ Finset.mem_erase.mpr ⟨hex_D₀' i, hDin i⟩
      obtain ⟨i, hi_fi⟩ := ih k g D (S.erase D₀) hcard_erase hDin_erase huniv
      exact hnone i hi_fi

/-- **B. H. Neumann's Infinite-Index Coset Theorem** (Neumann 1954; `ConjugationTests.md` §3):
In *any* group `G`, if finitely many left cosets `g_i • D_i` (`i : Fin n`) cover `G`, then at
least one subgroup `D_i` has finite index (`(D_i).FiniteIndex`). -/
theorem neumann_infinite_index_cosets_not_univ {G : Type*} [Group G]
    (n : ℕ) (g : Fin n → G) (D : Fin n → Subgroup G)
    (huniv : (⋃ i : Fin n, (fun x ↦ g i * x) '' (D i : Set G)) = Set.univ) :
    ∃ i : Fin n, (D i).FiniteIndex := by
  let _ : DecidableEq (Subgroup G) := Classical.decEq _
  let S : Finset (Subgroup G) := Finset.univ.image D
  exact neumann_cosets_aux S.card n g D S le_rfl
    (fun i ↦ Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) huniv

/-- **Involution Fixed-Point Projection in Exponent `5`:** In any group `G` of exponent dividing
`5`, for any involutive endomorphism `θ : G →* G` (`∀ x, θ (θ x) = x`) and any `g : G`, the
element `g * (g⁻¹ * θ g) ^ 3` is fixed by `θ` (`θ (g * (g⁻¹ * θ g) ^ 3) = g * (g⁻¹ * θ g) ^ 3`). -/
theorem exponent_five_involution_fix_proj {G : Type*} [Group G]
    (h5 : IsExponentFive G) (θ : G →* G) (hθ : ∀ x : G, θ (θ x) = x) (g : G) :
    θ (g * (g⁻¹ * θ g) ^ 3) = g * (g⁻¹ * θ g) ^ 3 := by
  let δ := g⁻¹ * θ g
  have hθδ : θ δ = δ⁻¹ := by
    dsimp [δ]
    rw [map_mul, map_inv, hθ g]
    group
  have hθg : θ g = g * δ := by dsimp [δ]; group
  have hδ5 : δ ^ 5 = 1 := h5 δ
  have hδ_eq : δ * (δ⁻¹) ^ 3 = δ ^ 3 := by
    apply mul_right_cancel (b := δ ^ 2)
    have hl : (δ * (δ⁻¹) ^ 3) * δ ^ 2 = 1 := by
      simp only [pow_succ, pow_zero, one_mul]; group
    have hr : δ ^ 3 * δ ^ 2 = 1 := by rw [← pow_add, hδ5]
    rw [hl, hr]
  change θ (g * δ ^ 3) = g * δ ^ 3
  rw [map_mul, map_pow, hθδ, hθg, mul_assoc, hδ_eq]

end NeumannAndInvolution

/-! ## Section 5: Forward Reflections, FC Normal Closures & `ShiftOrbits.md` (`#48`, `#314`) -/

/-- Paper right-conjugation `x^y = y⁻¹ * x * y` (`ShiftOrbits.md`). -/
def paperConj {G : Type*} [Group G] (x y : G) : G := y⁻¹ * x * y

/-- Paper commutator `[x, y] = x⁻¹ * x^y = x⁻¹ * y⁻¹ * x * y` (`ShiftOrbits.md`). -/
def paperComm {G : Type*} [Group G] (x y : G) : G := x⁻¹ * paperConj x y

/-- The bracket `A(m, n) = [m, (m^n)²]` of the forward equation (`ShiftOrbits.md`). -/
def forwardA {G : Type*} [Group G] (m n : G) : G :=
  paperComm m ((paperConj m n) ^ 2)

/-- The conjugator `C(m, n) = m (m^n)²` of `ShiftOrbits.md`. -/
def forwardC {G : Type*} [Group G] (m n : G) : G :=
  m * (paperConj m n) ^ 2

/-- The forward word `I(m, n) = [[m, (m^n)²], n⁻² m]` (`ShiftOrbits.md`, `#48`). -/
def forwardWord {G : Type*} [Group G] (m n : G) : G :=
  paperComm (forwardA m n) ((n ^ 2)⁻¹ * m)

/-- The reflected second factor `h_k(m, n) = ((n⁻¹ m^{-k})² m⁻¹)^{C(m, n)}` (`k : ℤ`,
`ShiftOrbits.md`). -/
def forwardHk {G : Type*} [Group G] (m n : G) (k : ℤ) : G :=
  paperConj (((n⁻¹ * m ^ (-k)) ^ 2) * m⁻¹) (forwardC m n)

section ShiftOrbitsFormalization

private lemma paperComm_eq_one_iff {G : Type*} [Group G] (x y : G) :
    paperComm x y = 1 ↔ Commute x y := by
  dsimp [paperComm, paperConj]
  change x⁻¹ * (y⁻¹ * x * y) = 1 ↔ x * y = y * x
  constructor
  · intro h
    calc x * y = (y * x) * (x⁻¹ * (y⁻¹ * x * y)) := by group
      _ = (y * x) * 1 := by rw [h]
      _ = y * x := mul_one _
  · intro h
    calc x⁻¹ * (y⁻¹ * x * y) = x⁻¹ * y⁻¹ * (x * y) := by group
      _ = x⁻¹ * y⁻¹ * (y * x) := by rw [h]
      _ = 1 := by group

/-- **Reflected Forward Equation Equivalence (`I(m⁻¹, m^k n) = 1 ↔ Commute A h_k`)**
(`ShiftOrbits.md` §"Two extra reflections"): In *any* group `G` (without any exponent assumption),
for any `m, n : G` and any `k : ℤ`, `forwardWord m⁻¹ (m ^ k * n) = 1` holds if and only if
`Commute (forwardA m n) (forwardHk m n k)`. -/
theorem reflection_forward_iff_comm_hk {G : Type*} [Group G] (m n : G) (k : ℤ) :
    forwardWord m⁻¹ (m ^ k * n) = 1 ↔ Commute (forwardA m n) (forwardHk m n k) := by
  have hp_refl : paperConj m⁻¹ (m ^ k * n) = (paperConj m n)⁻¹ := by
    dsimp [paperConj]
    have hmk : (m ^ k)⁻¹ * m⁻¹ * m ^ k = m⁻¹ := by
      have hc : Commute (m ^ k) m := Commute.zpow_self m k
      have hc' : m⁻¹ * m ^ k = m ^ k * m⁻¹ := hc.inv_right.symm.eq
      rw [mul_assoc ((m ^ k)⁻¹), hc']; group
    calc (m ^ k * n)⁻¹ * m⁻¹ * (m ^ k * n)
        = n⁻¹ * ((m ^ k)⁻¹ * m⁻¹ * m ^ k) * n := by group
      _ = n⁻¹ * m⁻¹ * n := by rw [hmk]
      _ = (n⁻¹ * m * n)⁻¹ := by group
  have hA_refl : forwardA m⁻¹ (m ^ k * n) =
      forwardC m n * forwardA m n * (forwardC m n)⁻¹ := by
    dsimp [forwardA]
    rw [hp_refl]
    dsimp [forwardC, paperComm, paperConj]
    simp only [sq]
    group
    simp only [zpow_two, mul_assoc]
  have hg_refl : ((m ^ k * n) ^ 2)⁻¹ * m⁻¹ = ((n⁻¹ * m ^ (-k)) ^ 2) * m⁻¹ := by
    rw [zpow_neg]
    simp only [sq]
    group
  dsimp [forwardWord, forwardHk]
  rw [hA_refl, hg_refl]
  let A := forwardA m n
  let C := forwardC m n
  let u := (n⁻¹ * m ^ (-k)) ^ 2 * m⁻¹
  change paperComm (C * A * C⁻¹) u = 1 ↔ Commute A (paperConj u C)
  rw [paperComm_eq_one_iff]
  change (C * A * C⁻¹) * u = u * (C * A * C⁻¹) ↔ A * (C⁻¹ * u * C) = (C⁻¹ * u * C) * A
  constructor
  · intro h
    calc A * (C⁻¹ * u * C) = C⁻¹ * ((C * A * C⁻¹) * u) * C := by group
      _ = C⁻¹ * (u * (C * A * C⁻¹)) * C := by rw [h]
      _ = (C⁻¹ * u * C) * A := by group
  · intro h
    calc (C * A * C⁻¹) * u = C * (A * (C⁻¹ * u * C)) * C⁻¹ := by group
      _ = C * ((C⁻¹ * u * C) * A) * C⁻¹ := by rw [h]
      _ = u * (C * A * C⁻¹) := by group

/-- **Reflection `k = -1` Equivalence (`I(m⁻¹, m⁻¹ n) = 1 ↔ Commute A (g^d)`)**
(`ShiftOrbits.md` §"The reflection with `k = -1`"): In any group `G` of exponent dividing `5`
satisfying the forward equation `forwardWord m n = 1`, with `g = (n ^ 2)⁻¹ * m` and
`d = paperConj g (n ^ 3)`,
`forwardWord m⁻¹ (m⁻¹ * n) = 1 ↔ Commute (forwardA m n) (paperConj g d)`. -/
theorem reflection_km1_iff_comm_gd {G : Type*} [Group G] (h5 : IsExponentFive G)
    (m n : G) (hfwd : forwardWord m n = 1) :
    let g := (n ^ 2)⁻¹ * m
    let d := paperConj g (n ^ 3)
    forwardWord m⁻¹ (m⁻¹ * n) = 1 ↔ Commute (forwardA m n) (paperConj g d) := by
  intro g d
  have hm1 : m ^ (-1 : ℤ) = m⁻¹ := zpow_neg_one m
  have hiff := reflection_forward_iff_comm_hk m n (-1)
  rw [hm1] at hiff
  rw [hiff]
  let A := forwardA m n
  have hAg : Commute A g := (paperComm_eq_one_iff A g).mp hfwd
  have hn5 : n ^ 5 = 1 := h5 n
  have hn3_inv : (n ^ 3)⁻¹ = n ^ 2 := by
    apply mul_left_cancel (a := n ^ 3)
    rw [mul_inv_cancel, ← pow_add, hn5]
  have hp_eq : paperConj m n = n * g * n := by
    dsimp [paperConj, g]; rw [sq]; group
  have hC_eq : forwardC m n = (paperConj m n) ^ 2 * m * A := by
    dsimp [forwardC, A, forwardA, paperComm, paperConj]; group
  have hnC : n⁻¹ * forwardC m n = g * d * g * A := by
    rw [hC_eq, hp_eq]
    have hm_eq : m = n ^ 2 * g := by dsimp [g]; group
    have hd_eq : d = n ^ 2 * g * n ^ 3 := by dsimp [d, paperConj]; rw [hn3_inv]
    calc n⁻¹ * ((n * g * n) ^ 2 * m * A)
        = n⁻¹ * ((n * g * n) * (n * g * n) * (n ^ 2 * g) * A) := by rw [hm_eq, sq]
      _ = g * (n ^ 2 * g * n ^ 3) * g * A := by
          simp only [pow_succ, pow_zero, one_mul]; group
      _ = g * d * g * A := by rw [hd_eq]
  have hhk_eq : forwardHk m n (-1) = paperConj (paperConj g d) (g * A) := by
    dsimp [forwardHk]
    rw [zpow_one]
    have hu_eq : (n⁻¹ * m) ^ 2 * m⁻¹ = n * g * n⁻¹ := by
      have hm_eq : m = n ^ 2 * g := by dsimp [g]; group
      rw [hm_eq]; simp only [sq]; group
    rw [hu_eq]
    calc paperConj (n * g * n⁻¹) (forwardC m n)
        = (n⁻¹ * forwardC m n)⁻¹ * g * (n⁻¹ * forwardC m n) := by dsimp [paperConj]; group
      _ = (g * d * g * A)⁻¹ * g * (g * d * g * A) := by rw [hnC]
      _ = (g * A)⁻¹ * (d⁻¹ * g * d) * (g * A) := by group
      _ = paperConj (paperConj g d) (g * A) := by dsimp [paperConj]
  rw [hhk_eq]
  have hcomm_gA : Commute A (g * A) := hAg.mul_right (Commute.refl A)
  constructor
  · intro hc
    have hc' := rCj_comm hc (g * A)⁻¹
    have h1 : rCj A (g * A)⁻¹ = A := by
      dsimp [rCj]
      calc (g * A)⁻¹⁻¹ * A * (g * A)⁻¹ = (g * A) * A * (g * A)⁻¹ := by group
        _ = (A * (g * A)) * (g * A)⁻¹ := by rw [hcomm_gA.symm.eq]
        _ = A := by group
    have h2 : rCj (paperConj (paperConj g d) (g * A)) (g * A)⁻¹ = paperConj g d := by
      dsimp [rCj, paperConj]; group
    rwa [h1, h2] at hc'
  · intro hc
    have hc' := rCj_comm hc (g * A)
    have h1 : rCj A (g * A) = A := by
      dsimp [rCj]
      calc (g * A)⁻¹ * A * (g * A) = (g * A)⁻¹ * (A * (g * A)) := by group
        _ = (g * A)⁻¹ * ((g * A) * A) := by rw [hcomm_gA.eq]
        _ = A := by group
    rwa [h1] at hc'

/-- **Dicman's Lemma in Exponent `5` (`FC` Element Normal Closure is Finite):** In any group `G`
of exponent dividing `5` (not even assumed finitely generated), if `x : G` has finite-index
centralizer (`(Subgroup.centralizer ({x} : Set G)).FiniteIndex`), then `Subgroup.normalClosure {x}`
is finite. -/
theorem fc_element_normalClosure_finite {G : Type*} [Group G] (h5 : IsExponentFive G)
    (x : G) (hfi : (Subgroup.centralizer ({x} : Set G)).FiniteIndex) :
    Finite ↥(Subgroup.normalClosure ({x} : Set G)) := by
  let C := Subgroup.centralizer ({x} : Set G)
  have _ : C.FiniteIndex := hfi
  have hQ_fin : Finite (G ⧸ C) := Subgroup.finiteIndex_iff_finite_quotient.mp inferInstance
  let _ : Fintype (G ⧸ C) := Fintype.ofFinite (G ⧸ C)
  let conjLift : G ⧸ C → G :=
    Quotient.lift (fun g : G ↦ g * x * g⁻¹) (fun a b hab ↦ by
      have hmem : a⁻¹ * b ∈ C := QuotientGroup.leftRel_apply.mp hab
      have hcomm : x * (a⁻¹ * b) = (a⁻¹ * b) * x :=
        Subgroup.mem_centralizer_iff.mp hmem x (Set.mem_singleton x)
      calc a * x * a⁻¹ = a * ((a⁻¹ * b) * x * (a⁻¹ * b)⁻¹) * a⁻¹ := by
            rw [← hcomm]; group
        _ = b * x * b⁻¹ := by group)
  let _ : DecidableEq G := Classical.decEq G
  let Cl : Finset G := Finset.univ.image conjLift
  have hCl_iff : ∀ y : G, y ∈ Cl ↔ ∃ g : G, g * x * g⁻¹ = y := by
    intro y
    constructor
    · intro hy
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨g, rfl⟩
    · rintro ⟨g, rfl⟩
      exact Finset.mem_image.mpr ⟨(g : G ⧸ C), Finset.mem_univ _, rfl⟩
  let N := Subgroup.normalClosure ({x} : Set G)
  have hN_eq_cl : N = Subgroup.closure (Cl : Set G) := by
    refine le_antisymm ?_ ?_
    · have hcl_norm : (Subgroup.closure (Cl : Set G)).Normal := by
        refine ⟨fun n hn g ↦ ?_⟩
        refine Subgroup.closure_induction
          (fun y hy ↦ by
            obtain ⟨u, rfl⟩ := (hCl_iff y).mp hy
            apply Subgroup.subset_closure
            exact (hCl_iff _).mpr ⟨g * u, by group⟩)
          (by simp)
          (fun a b _ _ iha ihb ↦ by
            rw [show g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) by group]
            exact Subgroup.mul_mem _ iha ihb)
          (fun a _ iha ↦ by
            rw [show g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ by group]
            exact Subgroup.inv_mem _ iha)
          hn
      have _ : (Subgroup.closure (Cl : Set G)).Normal := hcl_norm
      apply Subgroup.normalClosure_le_normal
      rw [Set.singleton_subset_iff]
      apply Subgroup.subset_closure
      exact (hCl_iff x).mpr ⟨1, by group⟩
    · rw [Subgroup.closure_le]
      intro y hy
      obtain ⟨g, rfl⟩ := (hCl_iff y).mp hy
      exact (inferInstance : N.Normal).conj_mem x
        (Subgroup.subset_normalClosure (Set.mem_singleton x)) g
  -- `N` is finitely generated by `Cl`:
  have hCl_in_N : ∀ y ∈ Cl, y ∈ N := fun y hy ↦ hN_eq_cl ▸ Subgroup.subset_closure hy
  have hN_fg : Group.FG ↥N := by
    let S_N : Finset ↥N := Cl.attach.image (fun y ↦ ⟨y.1, hCl_in_N y.1 y.2⟩)
    refine Group.fg_iff.mpr ⟨(S_N : Set ↥N), ?_, S_N.finite_toSet⟩
    apply top_unique
    rintro ⟨w, hw⟩ _
    have hw' : w ∈ Subgroup.closure (Cl : Set G) := hN_eq_cl ▸ hw
    suffices hp : ∃ hwN : w ∈ N, (⟨w, hwN⟩ : ↥N) ∈ Subgroup.closure (S_N : Set ↥N) by
      obtain ⟨_, hm⟩ := hp; exact hm
    refine Subgroup.closure_induction
      (fun y hy ↦ ⟨hCl_in_N y hy, Subgroup.subset_closure
        (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩))⟩)
      ⟨N.one_mem, Subgroup.one_mem _⟩
      (fun a b _ _ ⟨ha, iha⟩ ⟨hb, ihb⟩ ↦ ⟨N.mul_mem ha hb, Subgroup.mul_mem _ iha ihb⟩)
      (fun a _ ⟨ha, iha⟩ ↦ ⟨N.inv_mem ha, Subgroup.inv_mem _ iha⟩)
      hw'
  -- Every `y ∈ Cl` is conjugate to `x`, so `centralizer {y}` has finite index in `G`:
  have hcent_fi : ∀ y ∈ Cl, (Subgroup.centralizer ({y} : Set G)).FiniteIndex := by
    intro y hy
    obtain ⟨g, rfl⟩ := (hCl_iff y).mp hy
    have hmap :
        C.map (MulAut.conj g).toMonoidHom = Subgroup.centralizer ({g * x * g⁻¹} : Set G) := by
      ext u
      constructor
      · rintro ⟨c, hc, rfl⟩
        rw [Subgroup.mem_centralizer_iff]
        intro z hz; rw [Set.mem_singleton_iff.mp hz]
        have hcx : x * c = c * x := Subgroup.mem_centralizer_iff.mp hc x (Set.mem_singleton x)
        change (g * x * g⁻¹) * (g * c * g⁻¹) = (g * c * g⁻¹) * (g * x * g⁻¹)
        calc (g * x * g⁻¹) * (g * c * g⁻¹) = g * (x * c) * g⁻¹ := by group
          _ = g * (c * x) * g⁻¹ := by rw [hcx]
          _ = (g * c * g⁻¹) * (g * x * g⁻¹) := by group
      · intro hu
        have hux : (g * x * g⁻¹) * u = u * (g * x * g⁻¹) :=
          Subgroup.mem_centralizer_iff.mp hu _ (Set.mem_singleton _)
        refine ⟨g⁻¹ * u * g, ?_, by change g * (g⁻¹ * u * g) * g⁻¹ = u; group⟩
        change g⁻¹ * u * g ∈ Subgroup.centralizer ({x} : Set G)
        rw [Subgroup.mem_centralizer_iff]
        intro z hz; rw [Set.mem_singleton_iff.mp hz]
        calc x * (g⁻¹ * u * g) = g⁻¹ * ((g * x * g⁻¹) * u) * g := by group
          _ = g⁻¹ * (u * (g * x * g⁻¹)) * g := by rw [hux]
          _ = (g⁻¹ * u * g) * x := by group
    rw [← hmap]
    exact Subgroup.FiniteIndex.map_of_surjective C (MulAut.conj g).surjective
  -- Intersect `centralizer {y}` across all `y ∈ Cl`:
  have hinf_fi : ∀ E : Finset G, (∀ y ∈ E, (Subgroup.centralizer ({y} : Set G)).FiniteIndex) →
      ∃ Z₀ : Subgroup G, Z₀.FiniteIndex ∧
        ∀ y ∈ E, Z₀ ≤ Subgroup.centralizer ({y} : Set G) := by
    intro E
    induction E using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨⊤, inferInstance, fun _ hy ↦ (Finset.notMem_empty _ hy).elim⟩
    | insert a E' _ ih =>
      intro hE
      obtain ⟨Z', hfi_Z', hle_Z'⟩ := ih (fun y hy ↦ hE y (Finset.mem_insert_of_mem hy))
      have _ : (Subgroup.centralizer ({a} : Set G)).FiniteIndex :=
        hE a (Finset.mem_insert_self a E')
      have _ : Z'.FiniteIndex := hfi_Z'
      refine ⟨Subgroup.centralizer ({a} : Set G) ⊓ Z', inferInstance, fun y hy ↦ ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact inf_le_left
      · exact inf_le_right.trans (hle_Z' y hy')
  obtain ⟨Z₀, hZ₀_fi, hZ₀_le⟩ := hinf_fi Cl hcent_fi
  have _ : Z₀.FiniteIndex := hZ₀_fi
  let ZN : Subgroup ↥N := Z₀.subgroupOf N
  have _ : Group.FG ↥N := hN_fg
  have _ : ZN.FiniteIndex := inferInstanceAs (Z₀.subgroupOf N).FiniteIndex
  have hZ₀_cent_N : ∀ z ∈ Z₀, ∀ n ∈ N, z * n = n * z := by
    intro z hz n hn
    rw [hN_eq_cl] at hn
    refine Subgroup.closure_induction
      (fun y hy ↦ (Subgroup.mem_centralizer_iff.mp (hZ₀_le y hy hz) y (Set.mem_singleton y)).symm)
      (by group)
      (fun a b _ _ iha ihb ↦ by rw [← mul_assoc, iha, mul_assoc, ihb, ← mul_assoc])
      (fun a _ iha ↦ by
        have h := congrArg (fun u ↦ a⁻¹ * u * a⁻¹) iha.symm
        simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one] using h)
      hn
  have hZN_comm : IsMulCommutative ↥ZN :=
    isMulCommutative_iff.mpr fun a b ↦ Subtype.ext (Subtype.ext (hZ₀_cent_N a.1.1 a.2 b.1.1 b.1.2))
  let _ : CommGroup ↥ZN :=
    Group.commGroupOfCenterEqTop (Subgroup.center_eq_top_iff.mpr hZN_comm)
  have hZN_tors : IsMulTorsion ↥ZN := fun a ↦
    isOfFinOrder_iff_pow_eq_one.mpr ⟨5, by decide, Subtype.ext (Subtype.ext (h5 a.1.1))⟩
  have _ : Finite ↥ZN := CommGroup.finite_of_fg_isMulTorsion ↥ZN hZN_tors
  have hne := mul_ne_zero (Nat.card_pos (α := ↥ZN)).ne' ZN.index_ne_zero
  rw [Subgroup.card_mul_index] at hne
  exact Nat.finite_of_card_ne_zero hne

/-- **`P6` Centralizer Finiteness Criterion (`[G : C_G(m⁻¹ n⁻¹)] < ∞ ⟹ Finite G`):** In any
group `G` of exponent dividing `5` generated by `m, n : G`, if `m⁻¹ * n⁻¹` has finite-index
centralizer in `G` (as established for order-`6` stabilizer `P6` via `[G : C_G(m⁻¹ n⁻¹)] ≤ 25`),
then `G` is finite. -/
theorem finiteness_of_mn_inv_centralizer_finiteIndex {G : Type*} [Group G]
    (h5 : IsExponentFive G) (m n : G)
    (hgen : Subgroup.closure ({m, n} : Set G) = ⊤)
    (hfi : (Subgroup.centralizer ({m⁻¹ * n⁻¹} : Set G)).FiniteIndex) :
    Finite G := by
  let N := Subgroup.normalClosure ({m⁻¹ * n⁻¹} : Set G)
  have _ : Finite ↥N := fc_element_normalClosure_finite h5 (m⁻¹ * n⁻¹) hfi
  let π : G →* (G ⧸ N) := QuotientGroup.mk' N
  have hmn_one : π (m⁻¹ * n⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
  have hn_eq : π n = (π m)⁻¹ := by
    rw [map_mul, map_inv, map_inv] at hmn_one
    calc π n = ((π m)⁻¹ * (π n)⁻¹)⁻¹ * (π m)⁻¹ := by group
      _ = 1⁻¹ * (π m)⁻¹ := by rw [hmn_one]
      _ = (π m)⁻¹ := by group
  have hQ_cyc : ∀ q : G ⧸ N, ∃ r : Fin 5, q = (π m) ^ r.1 := by
    have hm5 : (π m) ^ 5 = 1 := by rw [← map_pow, h5 m, map_one]
    have hpow_mod : ∀ k : ℕ, (π m) ^ k = (π m) ^ (k % 5) := by
      intro k
      have hdiv : k = k % 5 + 5 * (k / 5) := (Nat.mod_add_div k 5).symm
      conv_lhs => rw [hdiv, pow_add, pow_mul, hm5, one_pow, mul_one]
    let C5 : Subgroup (G ⧸ N) :=
      { carrier := {q : G ⧸ N | ∃ r : Fin 5, q = (π m) ^ r.1}
        one_mem' := ⟨0, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨r₁, rfl⟩ ⟨r₂, rfl⟩
          refine ⟨⟨(r₁.1 + r₂.1) % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩
          rw [← pow_add, hpow_mod]
        inv_mem' := by
          rintro _ ⟨r, rfl⟩
          refine ⟨⟨(5 - r.1) % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩
          apply mul_left_cancel (a := (π m) ^ r.1)
          rw [mul_inv_cancel, ← hpow_mod (5 - r.1), ← pow_add]
          have hsum : r.1 + (5 - r.1) = 5 := Nat.add_sub_of_le (Nat.le_of_lt r.2)
          rw [hsum, hm5] }
    have hC5_top : C5 = ⊤ := by
      apply top_unique
      intro q _
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
      change π g ∈ C5
      have hg : g ∈ Subgroup.closure ({m, n} : Set G) := by rw [hgen]; trivial
      refine Subgroup.closure_induction
        (fun u hu ↦ by
          rcases Set.mem_insert_iff.mp hu with rfl | hu'
          · exact ⟨1, by change π u = (π u) ^ 1; rw [pow_one]⟩
          · obtain rfl := Set.mem_singleton_iff.mp hu'
            rw [hn_eq]
            exact C5.inv_mem ⟨1, by change π m = (π m) ^ 1; rw [pow_one]⟩)
        C5.one_mem
        (fun a b _ _ iha ihb ↦ by rw [map_mul]; exact C5.mul_mem iha ihb)
        (fun a _ iha ↦ by rw [map_inv]; exact C5.inv_mem iha)
        hg
    intro q
    have hq : q ∈ C5 := by rw [hC5_top]; trivial
    exact hq
  have hQ_fin : Finite (G ⧸ N) := by
    refine Finite.of_surjective (fun r : Fin 5 ↦ (π m) ^ r.1) ?_
    intro q
    obtain ⟨r, hr⟩ := hQ_cyc q
    exact ⟨r, hr.symm⟩
  have _ : N.FiniteIndex := Subgroup.finiteIndex_iff_finite_quotient.mpr hQ_fin
  have hne := mul_ne_zero (Nat.card_pos (α := ↥N)).ne' N.index_ne_zero
  rw [Subgroup.card_mul_index] at hne
  exact Nat.finite_of_card_ne_zero hne

/-- **Row-Centralizer Finiteness Criterion (`Commute m A ∧ Commute (p²) A ⟹ Finite G`)**
(`ShiftOrbits.md` §`k = -2`, plus our `k = +1` and `Q8` collapses): In any group `G` of exponent
dividing `5` generated by `m, n : G`, if `A = forwardA m n = [m, (m^n)²]` commutes with both `m`
and `(m^n)²`, then `G` is finite. -/
theorem finiteness_of_commute_forwardA_mp2 {G : Type*} [Group G]
    (h5 : IsExponentFive G) (m n : G)
    (hgen : Subgroup.closure ({m, n} : Set G) = ⊤)
    (hcm : Commute m (forwardA m n))
    (hcp2 : Commute ((paperConj m n) ^ 2) (forwardA m n)) :
    Finite G := by
  let p := paperConj m n
  let p2 := p ^ 2
  let A := forwardA m n
  let H := Subgroup.closure ({m, p2} : Set G)
  have hmH : m ∈ H := Subgroup.subset_closure (by simp)
  have hp2H : p2 ∈ H := Subgroup.subset_closure (by simp)
  have hAH : A ∈ H := by
    dsimp [A, forwardA, paperComm, paperConj]
    exact H.mul_mem (H.inv_mem hmH) (H.mul_mem (H.mul_mem (H.inv_mem hp2H) hmH) hp2H)
  -- `A` is central in `H = ⟨m, p2⟩`:
  have hA_cent : ∀ h ∈ H, Commute A h := by
    intro h hh
    refine Subgroup.closure_induction
      (fun u hu ↦ by
        rcases Set.mem_insert_iff.mp hu with rfl | hu'
        · exact hcm.symm
        · obtain rfl := Set.mem_singleton_iff.mp hu'
          exact hcp2.symm)
      (Commute.one_right A)
      (fun _ _ _ _ ih1 ih2 ↦ ih1.mul_right ih2)
      (fun _ _ ih ↦ ih.inv_right)
      hh
  let Z_A : Subgroup ↥H :=
    { carrier := {u : ↥H | ∃ r : Fin 5, u.1 = A ^ r.1}
      one_mem' := ⟨0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨r₁, h₁⟩ ⟨r₂, h₂⟩
        refine ⟨⟨(r₁.1 + r₂.1) % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩
        change _ * _ = _
        rw [h₁, h₂, ← pow_add]
        have hdiv : r₁.1 + r₂.1 = (r₁.1 + r₂.1) % 5 + 5 * ((r₁.1 + r₂.1) / 5) :=
          (Nat.mod_add_div _ 5).symm
        conv_lhs => rw [hdiv, pow_add, pow_mul, h5 A, one_pow, mul_one]
      inv_mem' := by
        rintro _ ⟨r, hr⟩
        refine ⟨⟨(5 - r.1) % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩
        change (_ )⁻¹ = _
        rw [hr]
        apply mul_left_cancel (a := A ^ r.1)
        rw [mul_inv_cancel]
        have hmod : A ^ ((5 - r.1) % 5) = A ^ (5 - r.1) := by
          have hdiv : 5 - r.1 = (5 - r.1) % 5 + 5 * ((5 - r.1) / 5) :=
            (Nat.mod_add_div _ 5).symm
          conv_rhs => rw [hdiv, pow_add, pow_mul, h5 A, one_pow, mul_one]
        rw [hmod, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt r.2), h5 A] }
  have hZA_fin : Finite ↥Z_A := by
    refine Finite.of_surjective
      (fun r : Fin 5 ↦ (⟨⟨A ^ r.1, H.pow_mem hAH r.1⟩, r, rfl⟩ : ↥Z_A)) ?_
    rintro ⟨⟨u, huH⟩, r, hr⟩
    refine ⟨r, ?_⟩
    apply Subtype.ext; apply Subtype.ext
    exact hr.symm
  have hZA_norm : Z_A.Normal := by
    refine ⟨fun u ⟨r, hr⟩ h ↦ ⟨r, ?_⟩⟩
    change h.1 * u.1 * h.1⁻¹ = A ^ r.1
    rw [hr, ((hA_cent h.1 h.2).pow_left r.1).symm.eq]
    group
  have _ : Z_A.Normal := hZA_norm
  let QH := ↥H ⧸ Z_A
  let πH : ↥H →* QH := QuotientGroup.mk' Z_A
  let mQ := πH ⟨m, hmH⟩
  let p2Q := πH ⟨p2, hp2H⟩
  have hmp2_comm : mQ * p2Q = p2Q * mQ := by
    have hA_Z : πH ⟨A, hAH⟩ = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨1, by change A = A ^ 1; rw [pow_one]⟩
    have hid : (⟨p2, hp2H⟩ : ↥H)⁻¹ * ⟨m, hmH⟩ * ⟨p2, hp2H⟩ = ⟨m, hmH⟩ * ⟨A, hAH⟩ := by
      apply Subtype.ext
      change p2⁻¹ * m * p2 = m * A
      dsimp [A, forwardA, paperComm, paperConj, p2, p]
      simp only [sq]; group
    have hπ := congrArg πH hid
    rw [map_mul, map_mul, map_inv, map_mul, hA_Z, mul_one] at hπ
    change p2Q⁻¹ * mQ * p2Q = mQ at hπ
    calc mQ * p2Q = p2Q * (p2Q⁻¹ * mQ * p2Q) := by group
      _ = p2Q * mQ := by rw [hπ]
  have hmQ5 : mQ ^ 5 = 1 := by
    rw [← map_pow, show (⟨m, hmH⟩ : ↥H) ^ 5 = 1 from Subtype.ext (h5 m), map_one]
  have hp2Q5 : p2Q ^ 5 = 1 := by
    rw [← map_pow, show (⟨p2, hp2H⟩ : ↥H) ^ 5 = 1 from Subtype.ext (h5 p2), map_one]
  have hQH_fin : Finite QH := by
    have hmod_m : ∀ k : ℕ, mQ ^ k = mQ ^ (k % 5) := by
      intro k
      have hd : k = k % 5 + 5 * (k / 5) := (Nat.mod_add_div k 5).symm
      conv_lhs => rw [hd, pow_add, pow_mul, hmQ5, one_pow, mul_one]
    have hmod_p : ∀ k : ℕ, p2Q ^ k = p2Q ^ (k % 5) := by
      intro k
      have hd : k = k % 5 + 5 * (k / 5) := (Nat.mod_add_div k 5).symm
      conv_lhs => rw [hd, pow_add, pow_mul, hp2Q5, one_pow, mul_one]
    have hcomm_pow : ∀ a b : ℕ, mQ ^ a * p2Q ^ b = p2Q ^ b * mQ ^ a :=
      fun a b ↦ ((show Commute mQ p2Q from hmp2_comm).pow_left a).pow_right b
    let S25 : Subgroup QH :=
      { carrier := {q : QH | ∃ r s : Fin 5, q = mQ ^ r.1 * p2Q ^ s.1}
        one_mem' := ⟨0, 0, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨r₁, s₁, rfl⟩ ⟨r₂, s₂, rfl⟩
          refine ⟨⟨(r₁.1 + r₂.1) % 5, Nat.mod_lt _ (by decide)⟩,
            ⟨(s₁.1 + s₂.1) % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩
          calc (mQ ^ r₁.1 * p2Q ^ s₁.1) * (mQ ^ r₂.1 * p2Q ^ s₂.1)
              = mQ ^ r₁.1 * (p2Q ^ s₁.1 * mQ ^ r₂.1) * p2Q ^ s₂.1 := by group
            _ = (mQ ^ r₁.1 * mQ ^ r₂.1) * (p2Q ^ s₁.1 * p2Q ^ s₂.1) := by
                rw [← hcomm_pow r₂.1 s₁.1]; group
            _ = mQ ^ ((r₁.1 + r₂.1) % 5) * p2Q ^ ((s₁.1 + s₂.1) % 5) := by
                rw [← pow_add, ← pow_add, hmod_m, hmod_p]
        inv_mem' := by
          rintro _ ⟨r, s, rfl⟩
          refine ⟨⟨(5 - r.1) % 5, Nat.mod_lt _ (by decide)⟩,
            ⟨(5 - s.1) % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩
          apply mul_left_cancel (a := mQ ^ r.1 * p2Q ^ s.1)
          rw [mul_inv_cancel, eq_comm]
          dsimp
          calc (mQ ^ r.1 * p2Q ^ s.1) *
                (mQ ^ ((5 - r.1) % 5) * p2Q ^ ((5 - s.1) % 5))
              = (mQ ^ r.1 * mQ ^ (5 - r.1)) * (p2Q ^ s.1 * p2Q ^ (5 - s.1)) := by
                rw [← hmod_m (5 - r.1), ← hmod_p (5 - s.1)]
                calc (mQ ^ r.1 * p2Q ^ s.1) * (mQ ^ (5 - r.1) * p2Q ^ (5 - s.1))
                    = mQ ^ r.1 * (p2Q ^ s.1 * mQ ^ (5 - r.1)) * p2Q ^ (5 - s.1) := by group
                  _ = (mQ ^ r.1 * mQ ^ (5 - r.1)) * (p2Q ^ s.1 * p2Q ^ (5 - s.1)) := by
                      rw [← hcomm_pow (5 - r.1) s.1]; group
            _ = 1 := by
                rw [← pow_add, ← pow_add,
                  Nat.add_sub_of_le (Nat.le_of_lt r.2),
                  Nat.add_sub_of_le (Nat.le_of_lt s.2), hmQ5, hp2Q5, one_mul] }
    have hS25_top : S25 = ⊤ := by
      apply top_unique
      intro q _
      obtain ⟨⟨w, hw⟩, rfl⟩ := QuotientGroup.mk'_surjective Z_A q
      change πH ⟨w, hw⟩ ∈ S25
      dsimp [H] at hw
      refine Subgroup.closure_induction
        (fun u hu ↦ by
          rcases Set.mem_insert_iff.mp hu with rfl | hu'
          · exact ⟨1, 0, by change mQ = mQ ^ 1 * p2Q ^ 0; rw [pow_one, pow_zero, mul_one]⟩
          · obtain rfl := Set.mem_singleton_iff.mp hu'
            exact ⟨0, 1, by change p2Q = mQ ^ 0 * p2Q ^ 1; rw [pow_zero, pow_one, one_mul]⟩)
        (by rw [show (⟨1, H.one_mem⟩ : ↥H) = 1 from rfl, map_one]; exact S25.one_mem)
        (fun a b ha hb iha ihb ↦ by
          change πH (⟨a, ha⟩ * ⟨b, hb⟩) ∈ S25
          rw [map_mul]; exact S25.mul_mem iha ihb)
        (fun a ha iha ↦ by
          change πH (⟨a, ha⟩⁻¹) ∈ S25
          rw [map_inv]; exact S25.inv_mem iha)
        hw
    refine Finite.of_surjective (fun rs : Fin 5 × Fin 5 ↦ mQ ^ rs.1.1 * p2Q ^ rs.2.1) ?_
    intro q
    have hq : q ∈ S25 := by rw [hS25_top]; trivial
    obtain ⟨r, s, hrs⟩ := hq
    exact ⟨(r, s), hrs.symm⟩
  have _ : Finite ↥Z_A := hZA_fin
  have _ : Z_A.FiniteIndex := Subgroup.finiteIndex_iff_finite_quotient.mpr hQH_fin
  have hneH := mul_ne_zero (Nat.card_pos (α := ↥Z_A)).ne' Z_A.index_ne_zero
  rw [Subgroup.card_mul_index] at hneH
  have hH_fin : Finite ↥H := Nat.finite_of_card_ne_zero hneH
  -- Notice `p = (p^2)^3 ∈ H`, so `⟨m, n⁻¹ m n⟩ = H` is finite; apply
  -- `exponent_five_adjacent_finite_iff`!
  have hp_eq_p2 : p2 ^ 3 = p := by
    dsimp [p2]; rw [← pow_mul, show 2 * 3 = 5 + 1 from rfl, pow_succ, h5 p, one_mul]
  have hH_eq_adj : Subgroup.closure ({m, n⁻¹ * m * n} : Set G) = H := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      refine Set.pair_subset_iff.mpr ⟨hmH, ?_⟩
      change p ∈ H
      rw [← hp_eq_p2]; exact H.pow_mem hp2H 3
    · dsimp [H]
      rw [Subgroup.closure_le]
      let L := Subgroup.closure ({m, n⁻¹ * m * n} : Set G)
      exact Set.pair_subset_iff.mpr
        ⟨Subgroup.subset_closure (Set.mem_insert m _),
          L.pow_mem
            (Subgroup.subset_closure (Set.mem_insert_of_mem m (Set.mem_singleton (n⁻¹ * m * n)))) 2⟩
  have hadj_fin : Finite ↥(Subgroup.closure ({m, n⁻¹ * m * n} : Set G)) :=
    Finite.of_equiv _ (MulEquiv.subgroupCongr hH_eq_adj.symm).toEquiv
  have hmn_fin : Finite ↥(Subgroup.closure ({m, n} : Set G)) :=
    (exponent_five_adjacent_finite_iff h5 m n).mp hadj_fin
  exact Finite.of_equiv _ (hgen ▸ Subgroup.topEquiv).toEquiv

/-- **Simple-Residual Centralizer Contradiction (`ShiftOrbits.md` §`k = -1`):** If `P` contains an
infinite simple subgroup `T` with trivial centralizer (`Subgroup.centralizer (T : Set P) = ⊥`),
and a finite-index subgroup `D ≤ P` normalizes a nontrivial subgroup `K₀ ≤ T` (`K₀ ≠ ⊥`) that is
centralized by `z : P`, then `z = 1`. -/
theorem infinite_simple_residual_centralizer_contradiction {P : Type*} [Group P]
    (T : Subgroup P) (hT_inf : Infinite ↥T)
    (hT_simple : ∀ N : Subgroup ↥T, N.Normal → N = ⊥ ∨ N = ⊤)
    (hT_cent : Subgroup.centralizer (T : Set P) = ⊥)
    (D K₀ : Subgroup P) [hD_fi : D.FiniteIndex]
    (hK₀_le_T : K₀ ≤ T) (hK₀_ne : K₀ ≠ ⊥)
    (hD_norm_K₀ : ∀ d ∈ D, ∀ k ∈ K₀, d * k * d⁻¹ ∈ K₀)
    (z : P) (hz_cent : ∀ k ∈ K₀, Commute z k) :
    z = 1 := by
  -- Step 1: `(D.subgroupOf T).normalCore` is normal of finite index in infinite simple `↥T`,
  -- so `= ⊤`:
  let DT : Subgroup ↥T := D.subgroupOf T
  have _ : DT.FiniteIndex := inferInstanceAs (D.subgroupOf T).FiniteIndex
  let C_DT : Subgroup ↥T := DT.normalCore
  have hC_norm : C_DT.Normal := inferInstanceAs DT.normalCore.Normal
  have hC_fi : C_DT.FiniteIndex := inferInstanceAs DT.normalCore.FiniteIndex
  have hT_le_D : T ≤ D := by
    rcases hT_simple C_DT hC_norm with hbot | htop
    · have _ : (⊥ : Subgroup ↥T).FiniteIndex := hbot ▸ hC_fi
      have hQ_fin : Finite (↥T ⧸ (⊥ : Subgroup ↥T)) :=
        Subgroup.finiteIndex_iff_finite_quotient.mp inferInstance
      have hT_fin : Finite ↥T :=
        Finite.of_injective (QuotientGroup.mk' (⊥ : Subgroup ↥T)) (fun a b hab ↦ by
          have h1 : a⁻¹ * b ∈ (⊥ : Subgroup ↥T) := QuotientGroup.eq.mp hab
          rw [Subgroup.mem_bot] at h1
          exact inv_mul_eq_one.mp h1)
      exact (not_finite_iff_infinite.mpr hT_inf hT_fin).elim
    · intro t ht
      have ht_C : (⟨t, ht⟩ : ↥T) ∈ C_DT := by rw [htop]; trivial
      exact Subgroup.normalCore_le DT ht_C
  -- Step 2: `T ≤ D` normalizes `K₀`, making `K₀.subgroupOf T` normal and nontrivial in `↥T`,
  -- so `K₀ = T`:
  let KT : Subgroup ↥T := K₀.subgroupOf T
  have hKT_norm : KT.Normal :=
    ⟨fun k hk t ↦ hD_norm_K₀ t.1 (hT_le_D t.2) k.1 hk⟩
  have hKT_ne_bot : KT ≠ ⊥ := by
    intro hbot
    apply hK₀_ne
    rw [eq_bot_iff]
    intro k hk
    have hk_T : (⟨k, hK₀_le_T hk⟩ : ↥T) ∈ KT := hk
    rw [hbot, Subgroup.mem_bot] at hk_T
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val hk_T)
  have hK₀_eq_T : K₀ = T := by
    rcases hT_simple KT hKT_norm with hbot | htop
    · exact (hKT_ne_bot hbot).elim
    · refine le_antisymm hK₀_le_T (fun t ht ↦ ?_)
      have ht_KT : (⟨t, ht⟩ : ↥T) ∈ KT := by rw [htop]; trivial
      exact ht_KT
  -- Step 3: `z` centralizes `K₀ = T`, so `z ∈ centralizer T = ⊥`:
  have hz_in : z ∈ Subgroup.centralizer (T : Set P) := by
    rw [Subgroup.mem_centralizer_iff, ← hK₀_eq_T]
    exact fun k hk ↦ (hz_cent k hk).symm
  rwa [hT_cent, Subgroup.mem_bot] at hz_in

end ShiftOrbitsFormalization

/-! ## Axiom Audit -/

section AxiomAudit

#print axioms BurnsideFrontier.exponent_five_mixed_norm_sq_mul_sq
#print axioms BurnsideFrontier.exponent_five_triple_diff_mem_sq_diff_span
#print axioms BurnsideFrontier.exponent_five_diff_span_eq_sq_diff_span
#print axioms BurnsideFrontier.exponent_five_second_derived_comm_on_abelian_trivial
#print axioms BurnsideFrontier.exponent_five_perfect_commutator_perfect
#print axioms BurnsideFrontier.commuting_translate_two_engel
#print axioms BurnsideFrontier.exponent_five_two_centralizations_consec
#print axioms BurnsideFrontier.exponent_five_two_centralizations_all_five
#print axioms BurnsideFrontier.exponent_five_centralizer_conjugators_malcev_closed
#print axioms BurnsideFrontier.exponent_five_three_point_stab_derived_five
#print axioms BurnsideFrontier.exponent_five_three_shifts_derived_five_le
#print axioms BurnsideFrontier.exponent_five_three_shifts_generate_five
#print axioms BurnsideFrontier.exponent_five_adjacent_residual_three_shifts
#print axioms BurnsideFrontier.exponent_five_iterated_shift_comm_three_shifts
#print axioms BurnsideFrontier.neumann_infinite_index_cosets_not_univ
#print axioms BurnsideFrontier.exponent_five_involution_fix_proj
#print axioms BurnsideFrontier.reflection_forward_iff_comm_hk
#print axioms BurnsideFrontier.reflection_km1_iff_comm_gd
#print axioms BurnsideFrontier.fc_element_normalClosure_finite
#print axioms BurnsideFrontier.finiteness_of_mn_inv_centralizer_finiteIndex
#print axioms BurnsideFrontier.finiteness_of_commute_forwardA_mp2
#print axioms BurnsideFrontier.infinite_simple_residual_centralizer_contradiction

end AxiomAudit

end BurnsideFrontier


