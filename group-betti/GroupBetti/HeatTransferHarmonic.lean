-- group-betti/GroupBetti/HeatTransferHarmonic.lean
import GroupBetti.HeatTransferWeighted
import Mathlib.Topology.MetricSpace.Contracting

/-! Harmonic representatives for arbitrary finite step laws in
orthogonal representations with spectral gap. -/

noncomputable section
namespace GroupBetti.MW.HeatTransfer
open Finset Filter
open scoped ENNReal lp NNReal

variable {G E : Type*} [Group G] [DecidableEq G] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ν : StepMeasure G) (π : Burnside.Rep G E)

def average (v : G → E) := ∑ s ∈ ν.S, ν.w s • v s

def lazyAverage (x : E) := (1/2:ℝ) • (x + average ν (fun s => π s x))

omit [Group G] [DecidableEq G] [InnerProductSpace ℝ E] in
private theorem average_norm_aux [NormedSpace ℝ E] (v : G → E) :
    ‖∑ s ∈ ν.S, ν.w s • v s‖ ^ 2 ≤ ∑ s ∈ ν.S, ν.w s * ‖v s‖^2 := by
  have hh : ‖∑ s ∈ ν.S, ν.w s • v s‖ ≤ ∑ s ∈ ν.S, ν.w s * ‖v s‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun s h => ?_)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (ν.pos s h)]
  refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans ?_
  simpa only [Real.rpow_two] using Real.rpow_arith_mean_le_arith_mean_rpow
    ν.S ν.w (fun s => ‖v s‖) ν.pos ν.mass (fun _ _ => norm_nonneg _)
      (by norm_num : (1:ℝ) ≤ 2)

omit [DecidableEq G] in
private theorem lazy_variance (x : E) :
    (∑ s ∈ ν.S, ν.w s * ‖x - π s x‖^2) ≤ 4 * (‖x‖^2 - ‖lazyAverage ν π x‖^2) := by
  have h := average_norm_aux ν (fun s => x + π s x)
  simp only [smul_add, sum_add_distrib, ← sum_smul, ν.mass, one_smul] at h
  have hh : (∑ s ∈ ν.S, ν.w s * ‖x + π s x‖^2) +
      (∑ s ∈ ν.S, ν.w s * ‖x - π s x‖^2) = 4 * ‖x‖^2 := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ s ∈ ν.S, ν.w s * (4 * ‖x‖^2) := by
        refine sum_congr rfl fun s _ => ?_
        rw [← mul_add,parallelogram_law_with_norm ℝ,LinearIsometryEquiv.norm_map]
        ring
      _ = _ := by rw [← sum_mul,ν.mass,one_mul]
  rw [lazyAverage,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  unfold average
  linarith only [h,hh]

private theorem large_move {κ : ℝ} (_hκ : 0 < κ)
    (hgap : ∀ x : E, κ * ‖x‖ ≤ ∑ s ∈ symmetric ν, ‖x - π s x‖)
    (x : E) : ∃ t ∈ ν.S, κ / (symmetric ν).card * ‖x‖ ≤ ‖x - π t x‖ := by
  have hu : ν.S.Nonempty := by
    by_contra! h
    have h' := ν.mass
    simp [h] at h'
  obtain ⟨t,ht,hmax⟩ := ν.S.exists_max_image (fun s => ‖x - π s x‖) hu
  have hh : ∀ s ∈ symmetric ν, ‖x - π s x‖ ≤ ‖x - π t x‖ := by
    intro s hs
    rcases mem_insert.mp hs with rfl|hs
    · simp
    rcases mem_union.mp hs with hs|hs
    · exact hmax s hs
    obtain ⟨u,hu,rfl⟩ := mem_inv.mp hs
    rw [← LinearIsometryEquiv.norm_map (π u) (x - _), map_sub, ← Burnside.rep_mul,
      mul_inv_cancel]
    simpa [norm_sub_rev (π u x)] using hmax u hu
  have hn : 0 < ((symmetric ν).card:ℝ) := by
    exact_mod_cast card_pos.mpr (show (symmetric ν).Nonempty from ⟨1,by simp [symmetric]⟩)
  refine ⟨t,ht,?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hn,mul_comm _ ((symmetric ν).card:ℝ)]
  refine (hgap x).trans ?_
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul (symmetric ν) (fun s => ‖x - π s x‖) ‖x - π t x‖ hh

theorem lazy_contracts (hw : ∀ s ∈ ν.S, 0 < ν.w s)
    (hgap : ∃ κ : ℝ, 0 < κ ∧ ∀ x : E, κ * ‖x‖ ≤ ∑ s ∈ symmetric ν, ‖x - π s x‖) :
    ∃ r : ℝ≥0, r < 1 ∧ ∀ x : E, ‖lazyAverage ν π x‖ ≤ (r:ℝ) * ‖x‖ := by
  obtain ⟨κ,hκ,hgap⟩ := hgap
  have hu : ν.S.Nonempty := by
    by_contra! h
    have h' := ν.mass
    simp [h] at h'
  obtain ⟨s,hs,hmin⟩ := ν.S.exists_min_image ν.w hu
  have hn : 0 < ((symmetric ν).card:ℝ) := by
    exact_mod_cast card_pos.mpr (show (symmetric ν).Nonempty from ⟨1,by simp [symmetric]⟩)
  let k := κ / (symmetric ν).card
  have hk : 0 < k := div_pos hκ hn
  let ρ := max 0 (1 - ν.w s * k^2 / 4)
  have hm := hw s hs
  have hρ : 0 ≤ ρ := le_max_left _ _
  have hρ' : ρ < 1 := max_lt zero_lt_one (sub_lt_self _ (by positivity))
  refine ⟨⟨Real.sqrt ρ,Real.sqrt_nonneg _⟩,?_,fun x => ?_⟩
  · exact (Real.sqrt_lt hρ (by norm_num : (0:ℝ) ≤ 1)).mpr (by simpa using hρ')
  obtain ⟨t,ht,hmove⟩ := large_move ν π hκ hgap x
  have h : ν.w s * (k*‖x‖)^2 ≤ 4 * (‖x‖^2 - ‖lazyAverage ν π x‖^2) := by
    refine (mul_le_mul (hmin t ht) (pow_le_pow_left₀
      (mul_nonneg hk.le (norm_nonneg _)) hmove 2) (sq_nonneg _) (ν.pos t ht)).trans ?_
    exact (single_le_sum (f := fun t => ν.w t * ‖x - π t x‖^2)
      (fun t h => mul_nonneg (ν.pos t h) (sq_nonneg _)) ht).trans (lazy_variance ν π x)
  change _ ≤ Real.sqrt ρ * ‖x‖
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ Real.sqrt ρ * ‖x‖)).mp
  rw [mul_pow,Real.sq_sqrt hρ]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (show 1 - ν.w s * k^2/4 ≤ ρ from le_max_right _ _) (sq_nonneg _))
  linarith only [h]

/-- The non-symmetric averaging equation is invertible for every
orthogonal representation having a uniform displacement gap on the
symmetric closure of the positive support. -/
theorem solve_average [CompleteSpace E] (hw : ∀ s ∈ ν.S, 0 < ν.w s)
    (hgap : ∃ κ : ℝ, 0 < κ ∧ ∀ x : E, κ * ‖x‖ ≤ ∑ s ∈ symmetric ν, ‖x - π s x‖)
    (u : E) : ∃! v : E, v = u + average ν (fun s => π s v) := by
  obtain ⟨r,hr,hc⟩ := lazy_contracts ν π hw hgap
  let F (v : E) := (1/2:ℝ) • u + lazyAverage ν π v
  have hh (x y : E) : F x - F y = lazyAverage ν π (x - y) := by
    simp only [F,add_sub_add_left_eq_sub,lazyAverage,average,map_sub,
      smul_sub,sum_sub_distrib,smul_add]
    abel
  have hF : ContractingWith r F := by
    refine ⟨hr,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [dist_eq_norm,dist_eq_norm,hh]
    exact hc _
  let v := ContractingWith.fixedPoint F hF
  have hv : F v = v := hF.fixedPoint_isFixedPt
  refine ⟨v,?_,fun w hw => ?_⟩
  · have h : (2:ℝ) • F v - v = u + average ν (fun s => π s v) := by
      unfold F lazyAverage
      module
    simpa only [hv,two_smul,add_sub_cancel_right] using h
  · have hw' : F w = w := by
      dsimp only [F,lazyAverage]
      calc
        _ = (1/2:ℝ) • w + (1/2:ℝ) • (u + average ν (fun s => π s w)) := by module
        _ = w := by rw [← hw]; module
    by_contra hne
    have h : dist w v ≤ (r:ℝ) * dist w v := by
      have h := hc (w-v)
      rw [← hh,hw',hv] at h
      simpa only [dist_eq_norm] using h
    exact (not_le_of_gt (mul_lt_of_lt_one_left (dist_pos.mpr hne)
      (show (r:ℝ) < 1 from hr))) h

/-- The gap gives a nonzero, weighted harmonic representative
with no change of exponent. There are no assumptions on the order
of any element, or on symmetry or aperiodicity of the step law. -/
theorem weighted_harmonic {Ω : Type*} [Fintype Ω] (μ : Overlap.Law Ω) (step : Ω → G)
    (he : Burnside.Expands (symmetric (push μ step)))
    (h : ∃ b : G → ℓ²(G,ℝ), Burnside.Cocycle (Burnside.regular G) b ∧
      ¬Burnside.AlmostInner (Burnside.regular G) b) :
    ∃ b : G → G → ℝ, RegularCocycle b ∧ Harmonic (push μ step) b ∧
      (∀ g, Memℓp (b g) 2) ∧ ∃ g x, b g x ≠ 0 := by
  obtain ⟨b,hb,hn⟩ := h
  have hs : (symmetric (push μ step)).Nonempty := ⟨1,by simp [symmetric]⟩
  obtain ⟨v,hv,_⟩ := solve_average (push μ step) (Burnside.regular G) (push_pos μ step)
    (Burnside.regular_gap (E := ℝ) hs he) (average (push μ step) b)
  let c (g : G) := (b g : G → ℝ)
  have hc : RegularCocycle c := by
    intro g h x
    dsimp only [c]
    rw [hb]
    rfl
  refine ⟨center c v,center_cocycle hc v,center_harmonic _ ?_,?_,?_⟩
  · intro x
    have hh := congrArg (fun w : ℓ²(G,ℝ) => w x) hv
    simpa only [average,lp.coeFn_add,Pi.add_apply,lp.coeFn_sum,Finset.sum_apply,
      lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,Burnside.regular,Burnside.leftRegular_apply,P,c] using hh
  · intro g
    exact (b g - (v - Burnside.regular G g v)).property
  · by_contra! h
    apply hn
    intro K ε hε
    refine ⟨v,fun g _ => ?_⟩
    have heq : b g - (v - Burnside.regular G g v) = 0 := by
      exact lp.ext (funext fun x => h g x)
    simpa only [heq,norm_zero] using hε

end GroupBetti.MW.HeatTransfer
