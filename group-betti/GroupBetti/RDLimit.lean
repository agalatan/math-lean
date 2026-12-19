-- group-betti/GroupBetti/RDLimit.lean
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The rapid decay upper bound from growing moments
Arguments hold for every positive time exponent θ and include a zero
limiting norm. Comparing powers directly avoids division by that norm.
-/
namespace GroupBetti.MW.RD
open Filter Real
noncomputable section

/-- A fixed real power costs arbitrarily little at stretched exponential scale. -/
theorem absorb {θ d : ℝ} (hθ : 0 < θ) (hd : 0 < d) (K t : ℝ) :
    ∀ᶠ n : ℕ in atTop, K * (n:ℝ)^t ≤ exp (d * (n:ℝ)^θ) := by
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (t/θ) d hd).comp
    ((tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop)).const_mul K
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_le_const zero_lt_one] with n hn
  change K * (((n:ℝ)^θ)^(t/θ) * exp (-d * (n:ℝ)^θ)) ≤ 1 at hn
  rw [← Real.rpow_mul (by positivity : 0 ≤ (n:ℝ)), mul_div_cancel₀ _ hθ.ne',
    neg_mul,exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul] at hn
  exact hn

/-- Uniform in all admissible moment indices. -/
theorem rd_prefactor {a C s θ d : ℝ} (ha : 0 < a) (hC : 0 < C) (hs : 0 ≤ s)
    (hθ : 0 < θ) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (k:ℝ) ≤ a * (n:ℝ)^θ →
      C * (1 + ((k*n:ℕ):ℝ))^s ≤ exp (d * (n:ℝ)^θ) := by
  filter_upwards [eventually_ge_atTop (1:ℕ), absorb hθ hd (C * (1+a)^s) ((θ+1)*s)] with n hn ht
  intro k hk
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hm : 1 + ((k*n:ℕ):ℝ) ≤ (1+a) * (n:ℝ)^(θ+1) := by
    rw [Nat.cast_mul,rpow_add hn0,rpow_one]
    have h1 := one_le_rpow hn1 hθ.le
    linarith [one_le_mul_of_one_le_of_one_le h1 hn1, mul_le_mul_of_nonneg_right hk hn0.le]
  refine le_trans (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hm hs) hC.le) ?_
  rw [mul_rpow (by positivity) (by positivity), ← rpow_mul hn0.le, ← mul_assoc]
  exact ht

/-- The selected moment index grows proportionally to n^θ, while the
tested radius stays in the injectivity range even when m = 0. -/
theorem choose_moment {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) (m : ℕ) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in atTop, ∃ j : ℕ, 1 ≤ j ∧
      ((2*j*m:ℕ):ℝ) ≤ a * (n:ℝ)^θ ∧ b * (n:ℝ)^θ ≤ ((2*j:ℕ):ℝ) := by
  let b := a / (2*(m:ℝ)+2)
  have hb : 0 < b := by unfold b; positivity
  have he : b * (2*(m:ℝ)+2) = a := div_mul_cancel₀ _ (by positivity)
  have ht := ((tendsto_rpow_atTop hθ).comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop hb
  refine ⟨b,hb,?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with n hn
  let t := b * (n:ℝ)^θ
  change 1 ≤ t at hn
  let j := ⌊t⌋₊
  have hj : 1 ≤ j := Nat.floor_pos.mpr hn
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  refine ⟨j,hj,?_,?_⟩
  · have hbnd := mul_le_mul_of_nonneg_right
      (show (j:ℝ) ≤ t from Nat.floor_le (by unfold t; positivity))
      (show 0 ≤ 2*(m:ℝ)+2 by positivity)
    push_cast
    unfold t at hbnd
    linarith [congrArg (fun z => z * (n:ℝ)^θ) he]
  · push_cast
    change t ≤ 2*(j:ℝ)
    have hlt : t < (j:ℝ)+1 := Nat.lt_floor_add_one _
    linarith

/-- The subexponential cost in the radius is negligible after taking roots.
The case of zero source norm is included. -/
theorem upper_limit {a C s θ L : ℝ} {w : ℕ → ℝ} (ha : 0 < a) (hC : 0 < C) (hs : 0 ≤ s)
    (hθ : 0 < θ) (hL : 0 ≤ L) (m : ℕ)
    (hb : ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, ((2*j*m:ℕ):ℝ) ≤ a * (n:ℝ)^θ →
      (w n)^(2*j) ≤ C * (1 + ((2*j*m*n:ℕ):ℝ))^s * L^(2*j)) :
    ∀ r : ℝ, L < r → ∀ᶠ n in atTop, w n < r := by
  intro r hr
  have ht : Tendsto (fun x : ℝ => exp x * L) (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
    simpa using (continuous_exp.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto.mul_const L
  obtain ⟨d,hd,hdr⟩ := (Eventually.and (show ∀ᶠ d : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < d from self_mem_nhdsWithin) (ht.eventually_lt_const hr)).exists
  change 0 < d at hd
  obtain ⟨b,hb',h⟩ := choose_moment ha hθ m
  filter_upwards [h,hb,rd_prefactor ha hC hs hθ (mul_pos hb' hd)] with n hn hbn hpre
  obtain ⟨j,hj,hk,hj'⟩ := hn
  have he : C * (1 + ((2*j*m*n:ℕ):ℝ))^s ≤ (exp d)^(2*j) := by
    rw [← exp_nat_mul]
    refine (hpre _ hk).trans (exp_le_exp.mpr ?_)
    linarith [mul_le_mul_of_nonneg_right hj' hd.le]
  refine lt_of_le_of_lt (le_of_pow_le_pow_left₀ (n := 2*j) (by omega)
    (mul_nonneg (exp_pos d).le hL) ?_) hdr
  rw [mul_pow]
  exact (hbn j hk).trans (mul_le_mul_of_nonneg_right he (pow_nonneg hL _))

end
end GroupBetti.MW.RD
