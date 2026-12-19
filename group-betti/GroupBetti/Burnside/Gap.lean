-- group-betti/GroupBetti/Burnside/Gap.lean
import GroupBetti.Burnside.Heat
import GroupBetti.Burnside.Regular

/-! # Vertex expansion gives a spectral gap for regular coefficients -/

noncomputable section

namespace GroupBetti.Burnside
open scoped ENNReal lp Topology Pointwise
open Filter Finset

variable {G E : Type*} [Group G] [DecidableEq G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset G}

omit [Group G] [DecidableEq G] in
private theorem norm_sq_fin (f : ℓ²(G,E)) (A : Finset G) (hf : ∀ i ∉ A, f i = 0) :
    ‖f‖ ^ 2 = ∑ i ∈ A, ‖f i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum, tsum_eq_sum (s := A)]
  · simp only [real_inner_self_eq_norm_sq]
  · intro i hi
    simp [hf i hi]

private theorem mean_energy (hs : S.Nonempty) {δ : ℝ} (hd : 0 < δ)
    (he : ∀ A : Finset G, (1+2*δ) * (A.card : ℝ) ≤ ((S * A).card : ℝ))
    (f : ℓ²(G,E)) (A : Finset G) (hf : ∀ i ∉ A, f i = 0) :
    ‖(S.card : ℝ)⁻¹ • ∑ s ∈ S, leftRegular G E s f‖ ^ 2 ≤
      (1 - δ^2 / ((1+δ) * S.card)) * ‖f‖ ^ 2 := by
  have hoff : ∀ y ∉ S * A, ∀ s ∈ S, f (s⁻¹ * y) = 0 := by
    intro y hy s hs
    exact hf _ (fun h => hy (by simpa only [mul_inv_cancel_left] using mul_mem_mul hs h))
  rw [norm_sq_fin f A hf, norm_sq_fin _ (S * A)]
  · refine le_trans ?_ (energy_step hs hd he (fun i => ‖f i‖) (A := A) ?_)
    · refine sum_le_sum fun y _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
      simp only [averageStep, lp.coeFn_smul, lp.coeFn_sum, Pi.smul_apply, Finset.sum_apply,
        leftRegular_apply, norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    · intro i hi
      by_contra hn
      exact hi (by simp [hf i hn])
  · intro y hy
    simp only [lp.coeFn_smul, lp.coeFn_sum, Pi.smul_apply, Finset.sum_apply,
      leftRegular_apply, Finset.sum_eq_zero (hoff y hy), smul_zero]

/-- Uniform displacement bound for all multiplicities of the left regular
representation. Finite support is removed by Hilbert-space approximation. -/
theorem regular_gap (hs : S.Nonempty) (hexp : Expands S) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ f : ℓ²(G,E), κ * ‖f‖ ≤ ∑ s ∈ S, ‖f - leftRegular G E s f‖ := by
  obtain ⟨ε, hε, he⟩ := hexp
  let δ := ε / 2
  have hd : 0 < δ := by dsimp [δ]; positivity
  have he' : ∀ A : Finset G, (1+2*δ) * (A.card : ℝ) ≤ ((S * A).card : ℝ) := by
    rwa [show 1+2*δ = 1+ε by dsimp [δ]; ring]
  let ρ := max 0 (1 - δ^2 / ((1+δ) * (S.card : ℝ)))
  have hc : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hs
  have hr : 0 ≤ ρ := le_max_left _ _
  have hr' : ρ < 1 := max_lt zero_lt_one (sub_lt_self 1 (by positivity))
  have hsqrt : Real.sqrt ρ < 1 := (Real.sqrt_lt hr zero_le_one).mpr (by simpa using hr')
  refine ⟨S.card * (1 - Real.sqrt ρ), mul_pos hc (sub_pos.mpr hsqrt), fun f => ?_⟩
  let M := fun v : ℓ²(G,E) => (S.card : ℝ)⁻¹ • ∑ s ∈ S, leftRegular G E s v
  let u := fun A : Finset G => ∑ i ∈ A, lp.single (E := fun _ => E) 2 i (f i)
  have hu : Tendsto u atTop (𝓝 f) := lp.hasSum_single ENNReal.ofNat_ne_top f
  have hm : Tendsto (fun A => M (u A)) atTop (𝓝 (M f)) := by
    exact (tendsto_finsetSum S (fun s _ =>
      ((leftRegular G E s).continuous.tendsto f).comp hu)).const_smul _
  have hb : ‖M f‖ ^ 2 ≤ ρ * ‖f‖ ^ 2 := by
    refine le_of_tendsto_of_tendsto' (hm.norm.pow 2) ((hu.norm.pow 2).const_mul ρ) (fun A => ?_)
    refine (mean_energy hs hd he' (u A) A ?_).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    intro i hi
    dsimp [u]
    rw [lp.coeFn_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    rw [lp.single_apply, Pi.single_eq_of_ne (show i ≠ j by rintro rfl; exact hi hj)]
  have hnorm := Real.le_sqrt_of_sq_le hb
  rw [Real.sqrt_mul hr, Real.sqrt_sq (norm_nonneg _)] at hnorm
  have hmove : (S.card : ℝ) • (f - M f) = ∑ s ∈ S, (f - leftRegular G E s f) := by
    rw [smul_sub, sum_sub_distrib, sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
    dsimp [M]
    rw [smul_inv_smul₀ hc.ne']
  have htri := norm_sum_le S (fun s => f - leftRegular G E s f)
  rw [← hmove, norm_smul, Real.norm_eq_abs, abs_of_pos hc] at htri
  apply le_trans _ htri
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc.le
  linarith [norm_le_norm_sub_add f (M f)]

end GroupBetti.Burnside

end
