-- group-betti/GroupBetti/Asymptotic.lean
import GroupBetti.BoundedExponent
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Absorbing polynomial losses in stretched exponential and power tails -/
namespace GroupBetti.MW
open Filter Real

private theorem poly_loss (d : ℕ) {K : ℝ} (hK : 0 ≤ K) {n : ℕ} (hn : 1 ≤ n) :
    K * ((n:ℝ)+1)^d ≤ K * 2^d * (n:ℝ)^d := by
  rw [mul_assoc, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hK
  exact pow_le_pow_left₀ (by positivity)
    (by have : (1:ℝ) ≤ n := by exact_mod_cast hn
        linarith) d

/-- Absorb at any strictly smaller exponent, for any stretching parameter. -/
theorem absorb_stretched (d : ℕ) {K R c θ : ℝ} (hK : 0 ≤ K) (hθ : 0 < θ) (hc : c < R) :
    ∀ᶠ n : ℕ in atTop, K * ((n:ℝ)+1)^d * exp (-(R * (n:ℝ)^θ)) ≤
      exp (-(c * (n:ℝ)^θ)) := by
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((d:ℝ)/θ) (R-c)
      (sub_pos.mpr hc)).comp ((tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop)
    ).const_mul (K * 2^d)
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop (1:ℕ), ht.eventually_le_const zero_lt_one] with n hn h
  change K * 2^d * (((n:ℝ)^θ)^((d:ℝ)/θ) * exp (-(R-c) * (n:ℝ)^θ)) ≤ 1 at h
  rw [← Real.rpow_mul (by positivity : 0 ≤ (n:ℝ)), mul_div_cancel₀ _ (ne_of_gt hθ),
    rpow_natCast] at h
  calc
    _ ≤ K * 2^d * (n:ℝ)^d * exp (-(R * (n:ℝ)^θ)) :=
      mul_le_mul_of_nonneg_right (poly_loss d hK hn) (exp_pos _).le
    _ = K * 2^d * ((n:ℝ)^d * exp (-(R-c) * (n:ℝ)^θ)) * exp (-(c * (n:ℝ)^θ)) := by
      rw [show -(R * (n:ℝ)^θ) = -(R-c) * (n:ℝ)^θ + -(c * (n:ℝ)^θ) by ring, exp_add]
      ring
    _ ≤ _ := mul_le_of_le_one_left (exp_pos _).le h

theorem absorb_exp (d : ℕ) {K R : ℝ} (hK : 0 ≤ K) (hR : 0 < R) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      K * ((n:ℝ)+1)^d * exp (-(R * n)) ≤ exp (-(c * n)) := by
  refine ⟨R/2, by positivity, ?_⟩
  simpa only [Real.rpow_one] using
    absorb_stretched d hK zero_lt_one (half_lt_self hR)

/-- A polynomial prefactor of degree d loses at most d plus an
arbitrarily small positive amount from the power exponent. -/
theorem absorb_rpow (d : ℕ) {K R c : ℝ} (hK : 0 ≤ K) (hc : (d:ℝ)+c < R) :
    ∀ᶠ n : ℕ in atTop, K * ((n:ℝ)+1)^d * (n:ℝ)^(-R) ≤ (n:ℝ)^(-c) := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hc)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ), ht.eventually (eventually_ge_atTop (K*2^d))]
    with n hn h
  change K * 2^d ≤ (n:ℝ)^(R-((d:ℝ)+c)) at h
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  calc
    _ ≤ K * 2^d * (n:ℝ)^d * (n:ℝ)^(-R) :=
      mul_le_mul_of_nonneg_right (poly_loss d hK hn) (by positivity)
    _ ≤ (n:ℝ)^(R-((d:ℝ)+c)) * (n:ℝ)^d * (n:ℝ)^(-R) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hp, ← Real.rpow_add hp]
      congr 1
      ring

end GroupBetti.MW
