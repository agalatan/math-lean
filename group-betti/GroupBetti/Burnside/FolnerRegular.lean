-- group-betti/GroupBetti/Burnside/FolnerRegular.lean
import GroupBetti.Burnside.Folner
import GroupBetti.Burnside.Regular

/-! # Harmonic regular cocycles in the absence of expansion -/

noncomputable section

/-! ## The finite-boundary argument applied to regular cocycles -/

namespace GroupBetti.Burnside
open scoped Pointwise lp ENNReal RealInnerProductSpace
variable {G E : Type*} [Group G] [DecidableEq G]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [DecidableEq G] [Group G] [InnerProductSpace ℝ E] in
theorem lp_sum_sq_le (v : ℓ²(G,E)) (A : Finset G) :
    ∑ i ∈ A, ‖v i‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by rw [ENNReal.toReal_ofNat]; positivity
  have h := (lp.memℓp v).summable hp
  have hs := h.sum_le_tsum A (fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
  rw [← lp.norm_rpow_eq_tsum hp] at hs
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hs

/-- Without uniform expansion, every harmonic cocycle in a regular
representation, with arbitrary multiplicity, is identically zero. -/
theorem folner_leftRegular (S : Finset G) (h1 : 1 ∈ S)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hno : ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ A : Finset G,
      (1+ε) * (A.card : ℝ) ≤ ((S * A).card : ℝ))
    (b : G → ℓ²(G,E)) (hb : Cocycle (leftRegular G E) b)
    (hh : ∑ s ∈ S, b s = 0) : ∀ a : G, b a = 0 := by
  have test (v : E) (g x : G) : ⟪b g x, v⟫ = 0 := by
    let f : G → ℝ := fun y => ⟪b y⁻¹ 1, v⟫
    have hdiff (s y : G) : f (s⁻¹ * y) - f y = ⟪b s y, v⟫ := by
      simp only [f, mul_inv_rev, inv_inv, hb y⁻¹ s, lp.coeFn_add, Pi.add_apply,
                 leftRegular_apply, mul_one, inner_add_left, add_sub_cancel_left]
    have hf (y : G) : ∑ s ∈ S, f (s⁻¹ * y) = (S.card : ℝ) * f y := by
      have hy : ∑ s ∈ S, b s y = 0 := by
        have h := congrArg (fun z : ℓ²(G,E) => z y) hh
        simpa only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_zero, Pi.zero_apply] using h
      have hm : ∑ s ∈ S, (f (s⁻¹ * y) - f y) = 0 := by
        simp_rw [hdiff]
        rw [← sum_inner, hy, inner_zero_left]
      rwa [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_eq_zero] at hm
    have he (s : G) (_ : s ∈ S) : ∃ C : ℝ, ∀ A : Finset G,
        ∑ y ∈ A, (f (s⁻¹*y)-f y)^2 ≤ C := by
      refine ⟨‖b s‖ ^ 2 * ‖v‖ ^ 2, fun A => ?_⟩
      calc
        _ ≤ ∑ y ∈ A, ‖b s y‖ ^ 2 * ‖v‖ ^ 2 := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [hdiff, ← mul_pow, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) _
        _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (lp_sum_sq_le _ _) (sq_nonneg _)
    have h := folner_constant S h1 hsym hgen hno f hf he
    rw [← hdiff g x, h, h x, sub_self]
  intro a
  apply lp.ext
  funext x
  exact inner_self_eq_zero.mp (test (b a x) a x)

theorem folner_regular (S : Finset G) (h1 : 1 ∈ S)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hno : ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ A : Finset G,
      (1+ε) * (A.card : ℝ) ≤ ((S * A).card : ℝ))
    (b : G → ℓ²(G,ℝ)) (hb : Cocycle (regular G) b)
    (hh : ∑ s ∈ S, b s = 0) : ∀ a : G, b a = 0 :=
  folner_leftRegular S h1 hsym hgen hno b hb hh

end GroupBetti.Burnside

end
