-- group-betti/GroupBetti/GrowthMoment.lean
import GroupBetti.GrowthLaw

/-! # Uniform coordinate variance on groups of fast growth

A harmonic regular cocycle has zero mean at every time. Its coordinate
variance is a partial Green sum for the one-step variance. The argument
uses neither symmetry nor laziness.
-/
namespace GroupBetti.MW.HeatTransfer
open Finset Real
open scoped ENNReal Pointwise
noncomputable section

variable {G : Type*} [Group G] [DecidableEq G] (μ : StepMeasure G)
  {b : G → G → ℝ} {r : ℝ≥0∞}

/-- Uniform estimate for partial Green sums on any finite real power class. -/
theorem partial_green_bound (hw : ∀ s ∈ μ.S, 0 < μ.w s) (hg : FastGrowth μ.S)
    {p : ℝ} (hp : 1 ≤ p) {f : G → ℝ} (hf : Summable fun x => ‖f x‖ ^ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ x : G, (∑ i ∈ range n, ((P μ)^[i] f) x) ≤ C := by
  let a := fun i : ℕ => ((2*i+1:ℕ):ℝ) * Real.sqrt (energy μ (2*i))
  let M := ∑' x, ‖f x‖ ^ p
  have ha (i : ℕ) : 0 ≤ a i := by unfold a; positivity
  have hM : 0 ≤ M := tsum_nonneg fun _ => rpow_nonneg (norm_nonneg _) _
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq : 0 < p⁻¹ := inv_pos.mpr hp0
  let u := fun i : ℕ => (a i)^p⁻¹ * M^p⁻¹
  have hu : Summable u := (atomic_summable μ hw hg hq).mul_right _
  have hu0 (i) : 0 ≤ u i := mul_nonneg (rpow_nonneg (ha i) _) (rpow_nonneg hM _)
  have ht : 0 ≤ ∑' i, u i := tsum_nonneg hu0
  refine ⟨(∑' i, u i) + 1, by linarith, ?_⟩
  intro n x
  refine (sum_le_sum ?_).trans ((hu.sum_le_tsum (range n) (fun i _ => hu0 i)).trans
    (le_add_of_nonneg_right zero_le_one))
  intro i _
  have he := (iterate_Jensen μ hp f i x).trans
    (mean_bound μ (atomic_bound μ i) hf (fun _ => rpow_nonneg (norm_nonneg _) _) x)
  have h := rpow_le_rpow (rpow_nonneg (norm_nonneg _) _) he hq.le
  rw [rpow_rpow_inv (norm_nonneg _) hp0.ne', mul_rpow (ha i) hM] at h
  exact (le_abs_self _).trans h

def stepVariance (b : G → G → ℝ) (x : G) := ∑ s ∈ μ.S, μ.w s * (b s x)^2

omit [Group G] [DecidableEq G] in
theorem stepVariance_summable (hr : 2 ≤ r.toReal) (hm : ∀ g, Memℓp (b g) r) :
    Summable (fun x => ‖stepVariance μ b x‖ ^ (r.toReal / 2)) := by
  have hp : 1 ≤ r.toReal / 2 := by linarith
  have hr' : 0 < r.toReal := by linarith
  have hs : Summable (fun x => ∑ s ∈ μ.S, μ.w s * ‖b s x‖ ^ r.toReal) :=
    summable_sum fun s _ => ((hm s).summable hr').mul_left (μ.w s)
  apply hs.of_nonneg_of_le (fun _ => rpow_nonneg (norm_nonneg _) _)
  intro x
  have h0 : 0 ≤ stepVariance μ b x := sum_nonneg fun s h => mul_nonneg (μ.pos s h) (sq_nonneg _)
  rw [Real.norm_of_nonneg h0]
  have h := rpow_arith_mean_le_arith_mean_rpow μ.S μ.w (fun s => (b s x)^2)
    μ.pos μ.mass (fun _ _ => sq_nonneg _) hp
  refine h.trans (le_of_eq (sum_congr rfl ?_))
  intro s _
  rw [Real.norm_eq_abs, show r.toReal = 2 * (r.toReal / 2) by ring]
  congr 1
  rw [show 2 * (r.toReal / 2) / 2 = r.toReal / 2 by ring, rpow_mul (abs_nonneg _),
    rpow_two, sq_abs]

omit [DecidableEq G] in
theorem stepVariance_pos (hw : ∀ s ∈ μ.S, 0 < μ.w s)
    (hgen : Subgroup.closure (μ.S : Set G) = ⊤)
    (hb : RegularCocycle b) (hne : ∃ g x, b g x ≠ 0) : ∃ y : G, 0 < stepVariance μ b y := by
  have hn : ∃ s ∈ μ.S, ∃ y, b s y ≠ 0 := by
    by_contra! h
    have hu (x) : b 1 x = 0 := by simpa using hb 1 1 x
    have hall (g : G) : ∀ x, b g x = 0 := by
      have hg : g ∈ Subgroup.closure (μ.S : Set G) := by rw [hgen]; exact Subgroup.mem_top _
      induction hg using Subgroup.closure_induction with
      | one => exact hu
      | mem s hs => exact h s hs
      | mul s t _ _ hs ht => intro x; rw [hb, hs, ht, add_zero]
      | inv s _ hs =>
        intro x
        have h0 := hb s⁻¹ s x
        rw [inv_mul_cancel, hu, hs, add_zero] at h0
        exact h0.symm
    obtain ⟨g, x, hx⟩ := hne
    exact hx (hall g x)
  obtain ⟨s, hs, y, hy⟩ := hn
  exact ⟨y, (mul_pos (hw s hs) (sq_pos_of_ne_zero hy)).trans_le
    (single_le_sum (f := fun t => μ.w t * (b t y)^2)
      (fun t ht => mul_nonneg (μ.pos t ht) (sq_nonneg _)) hs)⟩

/-- The cocycle is centred at every time. -/
theorem endpoint_centered (hb : RegularCocycle b) (hh : Harmonic μ b) (n : ℕ) (x : G) :
    ∑ g ∈ μ.S^n, W μ n g * b g x = 0 := by
  induction n generalizing x with
  | zero =>
    have hu : b 1 x = 0 := by simpa using hb 1 1 x
    simp [W_zero, hu]
  | succ n ih =>
    rw [W_sum μ n (fun g => b g x)]
    refine Eq.trans (sum_congr rfl ?_) (hh x)
    intro s _
    have hstep (g : G) := hb s g x
    simp only [hstep, mul_add, sum_add_distrib, ih, add_zero, ← sum_mul, W_mass, one_mul]

/-- Orthogonality of martingale differences in the endpoint law. -/
theorem endpoint_variance (hb : RegularCocycle b) (hh : Harmonic μ b) (n : ℕ) (x : G) :
    ∑ g ∈ μ.S^n, W μ n g * (b g x)^2 =
      ∑ i ∈ range n, ((P μ)^[i] (stepVariance μ b)) x := by
  induction n generalizing x with
  | zero =>
    have hu : b 1 x = 0 := by simpa using hb 1 1 x
    simp [W_zero, hu]
  | succ n ih =>
    have he (s : G) :
        ∑ g ∈ μ.S^n, W μ n g * (b (s*g) x)^2 =
          (b s x)^2 + ∑ i ∈ range n, ((P μ)^[i] (stepVariance μ b)) (s⁻¹*x) := by
      have hterm (g) : W μ n g * (b (s*g) x)^2 =
          W μ n g * (b s x)^2 + (2*b s x) * (W μ n g * b g (s⁻¹*x)) +
            W μ n g * (b g (s⁻¹*x))^2 := by rw [hb]; ring
      simp_rw [hterm]
      rw [sum_add_distrib, sum_add_distrib, ← sum_mul, W_mass, ← mul_sum,
        endpoint_centered μ hb hh, mul_zero, add_zero, one_mul, ih]
    rw [W_sum μ n (fun g => (b g x)^2), sum_range_succ']
    simp_rw [he, mul_add, sum_add_distrib]
    rw [add_comm]
    simp only [Function.iterate_zero_apply]
    apply congrArg (· + stepVariance μ b x)
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [Function.iterate_succ_apply']; rfl

/-- Uniformly bounded second moments and a coordinate with positive
one-step variance, for any nonzero harmonic regular cocycle. -/
theorem growth_moment (hw : ∀ s ∈ μ.S, 0 < μ.w s) (hg : FastGrowth μ.S)
    (hgen : Subgroup.closure (μ.S : Set G) = ⊤)
    (hr : 2 ≤ r.toReal) (hb : RegularCocycle b) (hh : Harmonic μ b)
    (hm : ∀ g, Memℓp (b g) r) (hne : ∃ g x, b g x ≠ 0) :
    ∃ y : G, ∃ C : ℝ, 0 < C ∧ 0 < (∑ s ∈ μ.S, μ.w s * (b s y)^2) ∧
      (∀ n : ℕ, ∀ x : G, (∑ g ∈ μ.S^n, W μ n g * b g x) = 0) ∧
      (∀ n : ℕ, ∀ x : G, (∑ g ∈ μ.S^n, W μ n g * (b g x)^2) ≤ C) := by
  obtain ⟨y, hy⟩ := stepVariance_pos μ hw hgen hb hne
  obtain ⟨C, hC, h⟩ := partial_green_bound μ hw hg (by linarith : 1 ≤ r.toReal / 2)
    (stepVariance_summable μ hr hm)
  exact ⟨y, C, hC, hy, endpoint_centered μ hb hh,
    fun n x => (endpoint_variance μ hb hh n x).le.trans (h n x)⟩

end
end GroupBetti.MW.HeatTransfer
