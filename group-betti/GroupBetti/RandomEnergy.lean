-- group-betti/GroupBetti/RandomEnergy.lean
import GroupBetti.RandomBase
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Summability across all edges of a sparse array -/
namespace GroupBetti.MW.VN
open Filter MeasureTheory Finset
open scoped ENNReal Classical Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem ae_summable {F : ℕ → Ω → ℝ} (hi : ∀ n, Integrable (F n) P)
    (hp : ∀ n ω, 0 ≤ F n ω) (hs : Summable (fun n => ∫ ω, F n ω ∂P)) :
    ∀ᵐ ω ∂P, Summable (fun n => F n ω) := by
  let U (n : ℕ) (ω : Ω) := ENNReal.ofReal (F n ω)
  have hm (n : ℕ) : AEMeasurable (U n) P := (hi n).aemeasurable.ennreal_ofReal
  have he (n : ℕ) : (∫⁻ ω, U n ω ∂P) = ENNReal.ofReal (∫ ω, F n ω ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall (hp n))).symm
  have hf : (∫⁻ ω, ∑' n, U n ω ∂P) ≠ ∞ := by
    rw [lintegral_tsum hm]
    simp only [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (hp n)) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hf] with ω hω
  simpa only [U,ENNReal.toReal_ofReal (hp _ _)] using ENNReal.summable_toReal hω.ne

private theorem edge_factor (n : ℕ) :
    (Fintype.card (Ed n) : ℝ) * (1 / (size n:ℝ)^4) ≤ (1/4:ℝ)^n := by
  have he : Fintype.card (Ed n) ≤ (size n)^2 := by
    refine (Fintype.card_subtype_le (fun i : Idx n × Idx n => i.1 ≠ i.2)).trans ?_
    simp [Fintype.card_prod,Idx,sq]
  have hc : (Fintype.card (Ed n) : ℝ) ≤ (size n:ℝ)^2 := by exact_mod_cast he
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 1 / (size n:ℝ)^4)).trans ?_
  have hp : (0:ℝ) < size n := by unfold size; positivity
  calc
    _ = 1/(size n:ℝ)^2 := by field_simp
    _ ≤ _ := by
      unfold size
      push_cast
      rw [pow_right_comm,show (2:ℝ)^2 = 4 by norm_num,div_pow,one_pow]
      apply one_div_le_one_div_of_le (by positivity)
      rw [pow_succ]
      linarith [show 0 ≤ (4:ℝ)^n by positivity]

theorem ae_edges {f : ∀ n : ℕ, Ed n → Ω → ℂ}
    (hi : ∀ n i, Integrable (fun ω => ‖f n i ω‖^2) P)
    (hb : ∀ᶠ n in atTop, ∀ i, (∫ ω, ‖f n i ω‖^2 ∂P) ≤ 1/(size n:ℝ)^4) :
    ∀ᵐ ω ∂P, ∀ i : ∀ n, Ed n, Tendsto (fun n => f n (i n) ω) atTop (𝓝 0) := by
  let F (n : ℕ) (ω : Ω) := ∑ i : Ed n, ‖f n i ω‖^2
  have hp (n) (ω) : 0 ≤ F n ω := sum_nonneg (fun _ _ => sq_nonneg _)
  have hI (n) : Integrable (F n) P := integrable_finsetSum _ (fun i _ => hi n i)
  have hs : Summable (fun n => ∫ ω, F n ω ∂P) := by
    refine Summable.of_norm_bounded_eventually_nat
      (summable_geometric_of_lt_one (r:=(1/4:ℝ)) (by norm_num) (by norm_num)) ?_
    filter_upwards [hb] with n hn
    rw [Real.norm_of_nonneg (integral_nonneg (hp n))]
    unfold F
    rw [integral_finsetSum _ (fun i _ => hi n i)]
    refine (sum_le_sum (fun i _ => hn i)).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact edge_factor n
  filter_upwards [ae_summable hI hp hs] with ω hω
  intro i
  have he : Tendsto (fun n => ‖f n (i n) ω‖^2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hω.tendsto_atTop_zero
      (fun _ => sq_nonneg _) (fun n => single_le_sum (f:=fun i => ‖f n i ω‖^2)
        (fun _ _ => sq_nonneg _) (mem_univ (i n)))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)] using he.sqrt

end GroupBetti.MW.VN
