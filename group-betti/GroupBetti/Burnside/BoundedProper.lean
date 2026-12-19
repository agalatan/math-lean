-- group-betti/GroupBetti/Burnside/BoundedProper.lean
import GroupBetti.Burnside.Cyclic

/-! # Fixed points and the bounded or proper alternative -/

noncomputable section

/-! ## The bounded-orbit fixed point theorem in a real Hilbert space

The parallelogram law forces a minimizing sequence of centers for enclosing
balls to be Cauchy. The unique minimizing center is fixed by the action.
-/

namespace GroupBetti.Burnside
open Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every nonempty bounded family has a unique center at its least squared radius. -/
theorem enclosing_center [CompleteSpace E] {ι : Type*} (i₀ : ι) (f : ι → E) {C : ℝ}
    (h : ∀ i, ‖f i‖ ≤ C) :
    ∃ r : ℝ, r ≤ C ^ 2 ∧ ∃! v : E, ∀ i, ‖v - f i‖ ^ 2 ≤ r := by
  let S : Set ℝ := {r | ∃ v : E, ∀ i, ‖v - f i‖ ^ 2 ≤ r}
  have hC : 0 ≤ C := (norm_nonneg _).trans (h i₀)
  have hc : C ^ 2 ∈ S := by
    refine ⟨0, fun i => ?_⟩
    rw [zero_sub, norm_neg]
    exact (sq_le_sq₀ (norm_nonneg _) hC).2 (h i)
  have hl : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro r ⟨v, hv⟩
    exact (sq_nonneg _).trans (hv i₀)
  have gap (v w : E) (r s : ℝ)
      (hv : ∀ i, ‖v - f i‖ ^ 2 ≤ r) (hw : ∀ i, ‖w - f i‖ ^ 2 ≤ s) :
      ‖v - w‖ ^ 2 ≤ 2 * r + 2 * s - 4 * sInf S := by
    have hm : (2 * r + 2 * s - ‖v - w‖ ^ 2) / 4 ∈ S := by
      refine ⟨(1 / 2 : ℝ) • (v + w), fun i => ?_⟩
      have hp := parallelogram_law_with_norm ℝ (v - f i) (w - f i)
      rw [show v - f i + (w - f i) =
              (2 : ℝ) • ((1 / 2 : ℝ) • (v + w) - f i) by module,
          sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hp
      linarith [hv i, hw i]
    linarith [csInf_le hl hm]
  obtain ⟨r, _, hr, hS⟩ := exists_seq_tendsto_sInf (Set.nonempty_of_mem hc) hl
  change ∀ n, ∃ v : E, ∀ i, ‖v - f i‖ ^ 2 ≤ r n at hS
  choose v hv using hS
  have hcau : CauchySeq v := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have he : sInf S < sInf S + ε ^ 2 / 4 := lt_add_of_pos_right _ (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hr.eventually (gt_mem_nhds he))
    refine ⟨N, fun n hn m hm => ?_⟩
    rw [dist_eq_norm]
    apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
    linarith [gap _ _ _ _ (hv n) (hv m), hN n hn, hN m hm]
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcau
  have hx' (i : ι) : ‖x - f i‖ ^ 2 ≤ sInf S :=
    le_of_tendsto_of_tendsto' ((hx.sub tendsto_const_nhds).norm.pow 2) hr (fun n => hv n i)
  refine ⟨sInf S, csInf_le hl hc, x, hx', fun y hy => ?_⟩
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  linarith [gap y x _ _ hy hx', sq_nonneg ‖y - x‖]

variable {G : Type*} [Group G] [CompleteSpace E] {π : Rep G E} {b : G → E}

/-- An affine isometric action with bounded orbit of zero has a fixed point
within the same radius of zero. -/
theorem bounded_inner_radius (hb : Cocycle π b) {C : ℝ} (h : ∀ g, ‖b g‖ ≤ C) :
    ∃ v : E, ‖v‖ ≤ C ∧ ∀ g, b g = v - π g v := by
  obtain ⟨r, hr, v, hv, hu⟩ := enclosing_center (1 : G) b h
  have h1 : b 1 = 0 := by
    have he := hb 1 1
    simp at he
    exact he
  refine ⟨v, ?_, fun g => ?_⟩
  · have hv1 := (hv 1).trans hr
    rw [h1, sub_zero] at hv1
    exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (h 1))).1 hv1
  · apply eq_sub_iff_add_eq.mpr
    apply hu
    intro i
    obtain ⟨j, rfl⟩ := (Group.mulLeft_bijective g).surjective i
    rw [hb g j, add_sub_add_left_eq_sub, ← map_sub, LinearIsometryEquiv.norm_map]
    exact hv j

/-- Bounded cocycles in a real Hilbert space are inner. -/
theorem bounded_inner (hb : Cocycle π b) {C : ℝ} (h : ∀ g, ‖b g‖ ≤ C) : IsInner π b := by
  obtain ⟨v, _, hv⟩ := bounded_inner_radius hb h
  exact ⟨v, hv⟩

end GroupBetti.Burnside

namespace GroupBetti.Burnside
open Filter Finset
open scoped RealInnerProductSpace
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {π : Rep G E} {b : G → E}

theorem cofinite_commute (hb : Cocycle π b) (hmix : Mixing π) {C : ℝ} (hc : 0 ≤ C)
    (v : E) (hv : 2*C < ‖v‖) (h : G) (hh : ⟪π h v, v⟫ < 0) :
    ∀ᶠ g : G in cofinite, ‖b g - v‖ ≤ C → h*g ≠ g*h := by
  let z := b h + π h v - v
  have large : (2*C)^2 < ‖z‖^2 + ‖b h‖^2 := by
    have hpar : 0 ≤ ‖z + b h‖^2 := sq_nonneg _
    rw [norm_add_sq_real] at hpar
    have hdiff := norm_sub_sq_real z (b h)
    rw [show z - b h = π h v - v by unfold z; abel, norm_sub_sq_real,
        LinearIsometryEquiv.norm_map] at hdiff
    nlinarith [sq_lt_sq₀ (by positivity : 0 ≤ 2*C) (norm_nonneg v) |>.mpr hv]
  have lt : 0 < (‖z‖^2 + ‖b h‖^2 - (2*C)^2)/2 := by linarith
  filter_upwards [(hmix (b h) z).eventually_lt_const lt] with g hg hC hcomm
  have eq : π g (b h) - z = π h (b g - v) - (b g - v) := by
    have step := hb h g
    rw [hcomm, hb] at step
    unfold z
    rw [map_sub]
    calc
      _ = (b g + π g (b h)) - (b h + π h v) - (b g - v) := by abel
      _ = _ := by rw [step]; abel
  have bd : ‖π g (b h) - z‖ ≤ 2*C := by
    rw [eq]
    refine (norm_sub_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    linarith
  have sq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr bd
  rw [norm_sub_sq_real, LinearIsometryEquiv.norm_map] at sq
  linarith

theorem cofinite_angles (hb : Cocycle π b) (hmix : Mixing π) {C : ℝ} (hc : 0 ≤ C)
    (v : E) (hv : 2*C < ‖v‖) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ g : G in cofinite, ‖b g - v‖ ≤ C → ∀ i : ℕ, -ε ≤ ⟪π (g^i) v, v⟫ := by
  have bad : {h : G | ¬ -ε < ⟪π h v, v⟫}.Finite :=
    eventually_cofinite.mp ((hmix v v).eventually_const_lt (neg_lt_zero.mpr he))
  have hall : ∀ᶠ g : G in cofinite, ∀ h ∈ {h : G | ¬ -ε < ⟪π h v, v⟫},
      ‖b g - v‖ ≤ C → h * g ≠ g * h :=
    bad.eventually_all.mpr fun h hh =>
      cofinite_commute hb hmix hc v hv h ((le_of_not_gt hh).trans_lt (neg_lt_zero.mpr he))
  filter_upwards [hall] with g hg hC i
  exact le_of_not_gt fun hlt =>
    hg (g^i) (not_lt.mpr hlt.le) hC (Commute.refl g |>.pow_left i)

theorem cyclic_error (hb : Cocycle π b) {g : G} {m : ℕ} (hm : g ^ m = 1)
    {C : ℝ} {v : E} (hC : ‖b g - v‖ ≤ C) :
    (∑ i ∈ range m, ⟪π (g^i) v, v⟫) ≤ (m : ℝ) * C * ‖v‖ := by
  have hnorm : ‖∑ i ∈ range m, π (g^i) v‖ ≤ (m : ℝ) * C := by
    have eq : (∑ i ∈ range m, π (g^i) (v - b g)) = ∑ i ∈ range m, π (g^i) v := by
      simp only [map_sub, sum_sub_distrib, cyclic_sum hb hm, sub_zero]
    rw [← eq]
    refine (norm_sum_le _ _).trans ?_
    have q := (range m).sum_le_card_nsmul (fun i => ‖π (g^i) (v - b g)‖) C
      (fun i _ => by rw [LinearIsometryEquiv.norm_map, norm_sub_rev]; exact hC)
    simpa [nsmul_eq_mul] using q
  rw [← sum_inner]
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)))

theorem bounded_of_infinite_ball (hb : Cocycle π b) (hmix : Mixing π)
    {m : ℕ} (hm : 0 < m) (hexp : ∀ g : G, g ^ m = 1) {C : ℝ}
    (hi : {d : G | ‖b d‖ ≤ C}.Infinite) (a : G) :
    ‖b a‖ ≤ max 2 (m : ℝ) * C := by
  obtain ⟨d,hd⟩ := hi.nonempty
  have hc : 0 ≤ C := (norm_nonneg _).trans hd
  by_contra! h
  have hv : 2*C < ‖b a‖ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) hc) h
  have hbig : (m : ℝ)*C < ‖b a‖ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right _ _) hc) h
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hgap : 0 < ‖b a‖^2 - (m:ℝ)*C*‖b a‖ := by
    nlinarith [mul_lt_mul_of_pos_right hbig (by linarith : 0 < ‖b a‖)]
  let ε := (‖b a‖^2 - (m:ℝ)*C*‖b a‖) / (2*m)
  have he : 0 < ε := div_pos hgap (by positivity)
  have inf : {g : G | ‖b g - b a‖ ≤ C}.Infinite := by
    refine (hi.image (f := fun d => a*d) (mul_right_injective a).injOn).mono ?_
    rintro _ ⟨u,hu,rfl⟩
    change ‖b (a*u) - b a‖ ≤ C
    simpa [hb a u] using (show ‖b u‖ ≤ C from hu)
  obtain ⟨g, hg, ha⟩ := (inf.frequently_cofinite.and_eventually
    (cofinite_angles hb hmix hc (b a) hv he)).exists
  have hlim := cyclic_error hb (hexp g) (show ‖b g - b a‖ ≤ C from hg)
  have hsum := Finset.single_le_sum (s := range m)
    (f := fun i => ⟪π (g^i) (b a), b a⟫ + ε)
    (fun i _ => by linarith [ha hg i]) (mem_range.mpr hm)
  simp only [pow_zero, map_one, show (1 : E ≃ₗᵢ[ℝ] E) (b a) = b a from rfl, real_inner_self_eq_norm_sq,
    sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hsum
  have heq : ε * (2*(m:ℝ)) = ‖b a‖^2 - (m:ℝ)*C*‖b a‖ :=
    div_mul_cancel₀ _ (by positivity)
  linarith

theorem bounded_or_proper [CompleteSpace E] {m : ℕ} (hm : 0 < m)
    (hexp : ∀ g : G, g ^ m = 1) (hmix : Mixing π) (hb : Cocycle π b) :
    IsInner π b ∨ Proper b := by
  by_cases hp : Proper b
  · exact Or.inr hp
  unfold Proper at hp
  push Not at hp
  obtain ⟨C,hC⟩ := hp
  exact Or.inl (bounded_inner hb (bounded_of_infinite_ball hb hmix hm hexp hC))
end GroupBetti.Burnside

end
