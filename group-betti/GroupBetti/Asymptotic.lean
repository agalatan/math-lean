-- group-betti/GroupBetti/Asymptotic.lean
import GroupBetti.BoundedExponent
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Absorbing polynomial losses in stretched exponential bounds -/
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

end GroupBetti.MW
