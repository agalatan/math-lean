-- group-betti/GroupBetti/Burnside/Gap.lean
import GroupBetti.Burnside.Heat
import GroupBetti.Burnside.Regular

/-! # Expansion and closedness of regular coboundaries -/

noncomputable section

/-! Spectral gap and closedness of regular coboundaries from vertex expansion. -/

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

omit [DecidableEq G] in
/-- Uniform displacement on a finite set upgrades all almost inner cocycles to
inner ones. The approximants are indexed by finite tests and accuracy. -/
theorem inner_of_gap [CompleteSpace E] {π : Rep G E} {b : G → E}
    (hgap : ∃ κ : ℝ, 0 < κ ∧ ∀ f : E, κ * ‖f‖ ≤ ∑ s ∈ S, ‖f - π s f‖)
    (ha : AlmostInner π b) : IsInner π b := by
  classical
  obtain ⟨κ, hκ, hgap⟩ := hgap
  let δ := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hd : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose v hv using fun i : Finset G × ℕ => ha i.1 (δ i.2) (by dsimp [δ]; positivity)
  have hvC : CauchySeq v := by
    refine Metric.cauchySeq_iff.mpr (fun ε hε => ?_)
    have ht : Tendsto (fun n => (S.card : ℝ) * (δ n + δ n)) atTop (𝓝 0) := by
      simpa using (hd.add hd).const_mul (S.card : ℝ)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (mul_pos hκ hε)))
    refine ⟨(S, N), fun i hi j hj => ?_⟩
    rw [dist_eq_norm]
    apply lt_of_mul_lt_mul_left _ hκ.le
    refine (hgap _).trans_lt ?_
    have hstep (s : G) (hs : s ∈ S) :
        ‖(v i - v j) - π s (v i - v j)‖ ≤ δ i.2 + δ j.2 := by
      have h := norm_sub_le (b s - (v i - π s (v i))) (b s - (v j - π s (v j)))
      rw [← norm_neg, map_sub, show -(v i - v j - (π s (v i) - π s (v j))) =
        (b s - (v i - π s (v i))) - (b s - (v j - π s (v j))) by abel]
      exact h.trans (add_le_add (hv i s (hi.1 hs)).le (hv j s (hj.1 hs)).le)
    refine (Finset.sum_le_sum hstep).trans_lt ?_
    rw [sum_const, nsmul_eq_mul]
    linarith [hN i.2 hi.2, hN j.2 hj.2]
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hvC
  refine ⟨p, fun g => ?_⟩
  have hb : Tendsto (fun i => v i - π g (v i)) atTop (𝓝 (b g)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hd.eventually (gt_mem_nhds hε))
    refine eventually_atTop.2 ⟨({g}, N), fun i hi => ?_⟩
    rw [dist_comm, dist_eq_norm]
    exact (hv i g (hi.1 (Finset.mem_singleton_self g))).trans (hN i.2 hi.2)
  exact tendsto_nhds_unique hb (hp.sub (((π g).continuous.tendsto p).comp hp))

/-- Expansion closes the space of coboundaries for every Hilbert multiplicity. -/
theorem expanding_inner [CompleteSpace E] (he : Expands S)
    {b : G → ℓ²(G,E)} (ha : AlmostInner (leftRegular G E) b) :
    IsInner (leftRegular G E) b := by
  have hs : S.Nonempty := by
    by_contra hn
    obtain ⟨ε, hε, h⟩ := he
    have hz := h {1}
    simp [Finset.not_nonempty_iff_eq_empty.mp hn] at hz
    linarith
  exact inner_of_gap (regular_gap hs he) ha

end GroupBetti.Burnside

end
