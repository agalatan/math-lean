-- group-betti/GroupBetti/Scale.lean
import GroupBetti.Asymptotic

/-! # Simultaneous growth of tuple size, word cutoff and coefficient ball

The finite inequality keeps the growth argument separate from the choice
of scale. In the stretched exponential form, the argument allows any
positive stretching exponent and any fixed nonnegative prefactor.
-/

namespace GroupBetti.MW
open Real Filter

/-- Count a coefficient ball via the assumed exponential upper bound. -/
theorem scale_size {B α t : ℝ} (hB : 1 ≤ B) (hα : 0 ≤ α) (ht : 0 ≤ t)
    (n k M a T : ℕ) (hk : (k:ℝ) ≤ exp (α*t)) (hM : (M:ℝ) ≤ exp (α*t))
    (ha : (a:ℝ) ≤ B^(T+1)) (hT : (T:ℝ) ≤ α*t) :
    ((2+n+k+M+a+T : ℕ) : ℝ) ≤
      (B+5) * ((n:ℝ)+1) * exp (((1+log B)*α)*t) := by
  let E := exp (((1+log B)*α)*t)
  have hB' : 0 < B := by linarith
  have hL : 0 ≤ log B := log_nonneg hB
  have hE : exp (α*t) ≤ E := by
    unfold E
    apply exp_le_exp.mpr
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  have hE1 : 1 ≤ E := (one_le_exp (by positivity)).trans hE
  have hT' : (T:ℝ) ≤ E := by linarith [add_one_le_exp (α*t)]
  have hb : (a:ℝ) ≤ B * E := by
    apply ha.trans
    rw [pow_succ', ← exp_log hB', ← exp_nat_mul, exp_log hB']
    apply mul_le_mul_of_nonneg_left _ hB'.le
    apply exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hT hL, mul_nonneg hα ht]
  have hE' : E ≤ ((n:ℝ)+1)*E :=
    le_mul_of_one_le_left (by linarith) (by simp)
  have hn : (n:ℝ)+1 ≤ ((n:ℝ)+1)*E := le_mul_of_one_le_right (by positivity) hE1
  change _ ≤ (B+5) * ((n:ℝ)+1) * E
  push_cast
  linarith [mul_le_mul_of_nonneg_left hE' hB'.le]

theorem scale_bound (d : ℕ) {C R B α t : ℝ}
    (hC : 0 ≤ C) (hB : 1 ≤ B) (hα : 0 ≤ α) (ht : 0 ≤ t)
    (n k M a T : ℕ) (hk : (k:ℝ) ≤ exp (α*t)) (hM : (M:ℝ) ≤ exp (α*t))
    (ha : (a:ℝ) ≤ B^(T+1)) (hT : (T:ℝ) ≤ α*t) :
    C * ((2+n+k+M+a+T : ℕ) : ℝ)^d * exp (-(R*t)) ≤
      (C*(B+5)^d) * ((n:ℝ)+1)^d * exp (-((R-d*((1+log B)*α))*t)) := by
  have h := scale_size hB hα ht n k M a T hk hM ha hT
  calc
    _ ≤ C * ((B+5) * ((n:ℝ)+1) * exp (((1+log B)*α)*t))^d * exp (-(R*t)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) hC) (exp_pos _).le
    _ = _ := by
      rw [mul_pow, mul_pow, ← exp_nat_mul, mul_assoc C, mul_assoc C, mul_assoc,
        ← exp_add]
      ring_nf

/-- A common positive scale for both exponential cutoffs and the
coefficient radius. The rate is uniform in all four natural parameters. -/
theorem scale_stretched (d : ℕ) {C R B θ : ℝ}
    (hC : 0 ≤ C) (hR : 0 < R) (hB : 1 ≤ B) (hθ : 0 < θ) :
    ∃ α : ℝ, 0 < α ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ k M a T : ℕ, (k:ℝ) ≤ exp (α*(n:ℝ)^θ) → (M:ℝ) ≤ exp (α*(n:ℝ)^θ) →
        (a:ℝ) ≤ B^(T+1) → (T:ℝ) ≤ α*(n:ℝ)^θ →
        C * ((2+n+k+M+a+T : ℕ) : ℝ)^d * exp (-(R*(n:ℝ)^θ)) ≤ exp (-(c*(n:ℝ)^θ)) := by
  have hL := log_nonneg hB
  let α := (R/2)/(((d:ℝ)+1)*(1+log B))
  have hα : 0 < α := by unfold α; positivity
  have hc : R/2 < R-(d:ℝ)*((1+log B)*α) := by
    have he : α * (((d:ℝ)+1)*(1+log B)) = R/2 :=
      div_mul_cancel₀ _ (by positivity)
    linarith [mul_pos (by linarith : 0 < 1+log B) hα]
  have hB' : 0 < B := by linarith
  refine ⟨α,hα,R/2, by positivity, ?_⟩
  filter_upwards [absorb_stretched d (by positivity : 0 ≤ C*(B+5)^d) hθ hc] with n hn
  intro k M a T hk hM ha hT
  exact (scale_bound d hC hB hα.le (by positivity) n k M a T hk hM ha hT).trans hn

theorem scale (d : ℕ) {C R B : ℝ}
    (hC : 0 ≤ C) (hR : 0 < R) (hB : 1 ≤ B) :
    ∃ α : ℝ, 0 < α ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ k M a T : ℕ, (k:ℝ) ≤ exp (α*n) → (M:ℝ) ≤ exp (α*n) →
        (a:ℝ) ≤ B^(T+1) → (T:ℝ) ≤ α*n →
        C * ((2+n+k+M+a+T : ℕ) : ℝ)^d * exp (-(R*n)) ≤ exp (-(c*n)) := by
  simpa only [Real.rpow_one] using scale_stretched d hC hR hB zero_lt_one

end GroupBetti.MW
