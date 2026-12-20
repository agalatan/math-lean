-- BurnsideCocycles/Atom.lean
import BurnsideCocycles.Regular

/-! # A norm estimate from the largest mass of a fiber -/

namespace Burnside
open scoped ENNReal lp RealInnerProductSpace
variable {G E : Type*} [Group G] [DecidableEq G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma shift_single (g x : G) (v : E) :
    leftRegular G E g (lp.single 2 x v) = lp.single 2 (g * x) v := by
  apply lp.ext
  funext i
  rw [leftRegular_apply]
  by_cases hi : i = g * x
  · rw [hi, inv_mul_cancel_left, lp.single_apply_self, lp.single_apply_self]
  · have hn : g⁻¹ * i ≠ x := fun t => hi (inv_mul_eq_iff_eq_mul.mp t)
    rw [lp.single_apply_ne _ _ _ hn, lp.single_apply_ne _ _ _ hi]

/-- A subprobability average of translates of a point mass has norm controlled
by the square root of the largest fiber mass. -/
theorem atom_bound {A : Finset G} {p : G → ℝ} (f : G → G) (D : G → Prop) [DecidablePred D]
    {R : ℝ} (hR : 0 ≤ R) (hp : ∀ u ∈ A, 0 ≤ p u) (hm : ∑ u ∈ A, p u = 1)
    (hf : ∀ t, (∑ u ∈ A, if D u ∧ f u = t then p u else 0) ≤ R ^ 2)
    (x : G) (v : E) :
    ‖∑ u ∈ A, p u • (if D u then leftRegular G E (f u) (lp.single 2 x v) else 0)‖ ≤ R * ‖v‖ := by
  let w := fun u => if D u then leftRegular G E (f u) (lp.single 2 x v) else 0
  let y := ∑ u ∈ A, p u • w u
  have hat (t : G) : ⟪y, lp.single 2 (t * x) v⟫ ≤ R ^ 2 * ‖v‖ ^ 2 := by
    calc
      _ = (∑ u ∈ A, if D u ∧ f u = t then p u else 0) * ‖v‖ ^ 2 := by
        unfold y
        rw [sum_inner, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro u _
        rw [real_inner_smul_left]
        by_cases hd : D u
        · simp only [w, hd, ite_true, shift_single, lp.inner_single_right, true_and]
          by_cases h : f u = t
          · rw [h, lp.single_apply_self, real_inner_self_eq_norm_sq, ite_eq_left rfl]
          · have hn : t * x ≠ f u * x := fun h' => h (mul_right_cancel h'.symm)
            rw [lp.single_apply_ne _ _ _ hn, inner_zero_left, ite_eq_right h, mul_zero, zero_mul]
        · simp [w, hd]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hf t) (sq_nonneg _)
  have hy (u : G) : ⟪y, w u⟫ ≤ R ^ 2 * ‖v‖ ^ 2 := by
    unfold w
    split
    · rw [shift_single]
      exact hat (f u)
    · rw [inner_zero_right]
      positivity
  change ‖y‖ ≤ R * ‖v‖
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, ← real_inner_self_eq_norm_sq]
  calc
    _ = ∑ u ∈ A, p u * ⟪y, w u⟫ := by
      conv_lhs => rhs; unfold y
      simp only [inner_sum, real_inner_smul_right]
    _ ≤ ∑ u ∈ A, p u * (R ^ 2 * ‖v‖ ^ 2) :=
      Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hy u) (hp u hu)
    _ = _ := by rw [← Finset.sum_mul, hm, one_mul]

end Burnside
