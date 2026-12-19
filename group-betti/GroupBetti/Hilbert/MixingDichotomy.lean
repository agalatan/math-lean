-- group-betti/GroupBetti/Hilbert/MixingDichotomy.lean
import GroupBetti.Hilbert.BoundedProper
import GroupBetti.Hilbert.Cyclic

/-! # The bounded-or-proper dichotomy for mixing actions in bounded exponent

A commutation argument shows that an infinite sublevel set of a mixing Hilbert
cocycle on a group of bounded exponent forces the entire orbit to be bounded,
so the cocycle is inner. Completing squares along an order-five orbit yields
the sharp golden-ratio bound `(5 + √5) / 4`.
-/

noncomputable section

namespace GroupBetti.Hilbert
open Filter Finset
open scoped Topology RealInnerProductSpace
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {π : Rep G E} {b : G → E}

private theorem cofinite_commute (hb : Cocycle π b) (hmix : Mixing π) {C : ℝ} (hc : 0 ≤ C)
    (v : E) (hv : 2 * C < ‖v‖) (h : G) (hh : ⟪π h v, v⟫ < 0) :
    ∀ᶠ g : G in cofinite, ‖b g - v‖ ≤ C → h * g ≠ g * h := by
  let z := b h + π h v - v
  have large : (2 * C) ^ 2 < ‖z‖ ^ 2 + ‖b h‖ ^ 2 := by
    have hpar : 0 ≤ ‖z + b h‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real] at hpar
    have hdiff := norm_sub_sq_real z (b h)
    rw [show z - b h = π h v - v by unfold z; abel, norm_sub_sq_real,
      LinearIsometryEquiv.norm_map] at hdiff
    nlinarith [sq_lt_sq₀ (by positivity : 0 ≤ 2 * C) (norm_nonneg v) |>.mpr hv]
  have lt : 0 < (‖z‖ ^ 2 + ‖b h‖ ^ 2 - (2 * C) ^ 2) / 2 := by linarith
  filter_upwards [(hmix (b h) z).eventually_lt_const lt] with g hg hC hcomm
  have eq : π g (b h) - z = π h (b g - v) - (b g - v) := by
    have step := hb h g
    rw [hcomm, hb] at step
    unfold z
    rw [map_sub]
    calc
      _ = (b g + π g (b h)) - (b h + π h v) - (b g - v) := by abel
      _ = _ := by rw [step]; abel
  have bd : ‖π g (b h) - z‖ ≤ 2 * C := by
    rw [eq]
    refine (norm_sub_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    linarith
  have sq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr bd
  rw [norm_sub_sq_real, LinearIsometryEquiv.norm_map] at sq
  linarith

private theorem cofinite_angles (hb : Cocycle π b) (hmix : Mixing π) {C : ℝ} (hc : 0 ≤ C)
    (v : E) (hv : 2 * C < ‖v‖) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ g : G in cofinite, ‖b g - v‖ ≤ C → ∀ i : ℕ, -ε ≤ ⟪π (g ^ i) v, v⟫ := by
  have bad : {h : G | ¬ -ε < ⟪π h v, v⟫}.Finite :=
    eventually_cofinite.mp ((hmix v v).eventually_const_lt (neg_lt_zero.mpr he))
  have hall : ∀ᶠ g : G in cofinite, ∀ h ∈ {h : G | ¬ -ε < ⟪π h v, v⟫},
      ‖b g - v‖ ≤ C → h * g ≠ g * h :=
    bad.eventually_all.mpr fun h hh =>
      cofinite_commute hb hmix hc v hv h ((le_of_not_gt hh).trans_lt (neg_lt_zero.mpr he))
  filter_upwards [hall] with g hg hC i
  exact le_of_not_gt fun hlt =>
    hg (g ^ i) (not_lt.mpr hlt.le) hC (Commute.refl g |>.pow_left i)

private theorem cyclic_error (hb : Cocycle π b) {g : G} {m : ℕ} (hm : g ^ m = 1)
    {C : ℝ} {v : E} (hC : ‖b g - v‖ ≤ C) :
    (∑ i ∈ range m, ⟪π (g ^ i) v, v⟫) ≤ (m : ℝ) * C * ‖v‖ := by
  have hnorm : ‖∑ i ∈ range m, π (g ^ i) v‖ ≤ (m : ℝ) * C := by
    have eq : (∑ i ∈ range m, π (g ^ i) (v - b g)) = ∑ i ∈ range m, π (g ^ i) v := by
      simp only [map_sub, sum_sub_distrib, cyclic_sum hb hm, sub_zero]
    rw [← eq]
    refine (norm_sum_le _ _).trans ?_
    have q := (range m).sum_le_card_nsmul (fun i => ‖π (g ^ i) (v - b g)‖) C
      (fun i _ => by rw [LinearIsometryEquiv.norm_map, norm_sub_rev]; exact hC)
    simpa [nsmul_eq_mul] using q
  rw [← sum_inner]
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)))

/-- An infinite sublevel set of a mixing cocycle in bounded exponent bounds the
entire cocycle uniformly. -/
theorem bounded_of_infinite_ball (hb : Cocycle π b) (hmix : Mixing π)
    {m : ℕ} (hm : 0 < m) (hexp : ∀ g : G, g ^ m = 1) {C : ℝ}
    (hi : {d : G | ‖b d‖ ≤ C}.Infinite) (a : G) :
    ‖b a‖ ≤ max 2 (m : ℝ) * C := by
  obtain ⟨d, hd⟩ := hi.nonempty
  have hc : 0 ≤ C := (norm_nonneg _).trans hd
  by_contra! h
  have hv : 2 * C < ‖b a‖ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) hc) h
  have hbig : (m : ℝ) * C < ‖b a‖ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right _ _) hc) h
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  have hgap : 0 < ‖b a‖ ^ 2 - (m : ℝ) * C * ‖b a‖ := by
    nlinarith [mul_lt_mul_of_pos_right hbig (by linarith : 0 < ‖b a‖)]
  let ε := (‖b a‖ ^ 2 - (m : ℝ) * C * ‖b a‖) / (2 * m)
  have he : 0 < ε := div_pos hgap (by positivity)
  have inf : {g : G | ‖b g - b a‖ ≤ C}.Infinite := by
    refine (hi.image (f := fun d => a * d) (mul_right_injective a).injOn).mono ?_
    rintro _ ⟨u, hu, rfl⟩
    change ‖b (a * u) - b a‖ ≤ C
    simpa [hb a u] using (show ‖b u‖ ≤ C from hu)
  obtain ⟨g, hg, ha⟩ := (inf.frequently_cofinite.and_eventually
    (cofinite_angles hb hmix hc (b a) hv he)).exists
  have hlim := cyclic_error hb (hexp g) (show ‖b g - b a‖ ≤ C from hg)
  have hsum := Finset.single_le_sum (s := range m)
    (f := fun i => ⟪π (g ^ i) (b a), b a⟫ + ε)
    (fun i _ => by linarith [ha hg i]) (mem_range.mpr hm)
  simp only [pow_zero, map_one, show (1 : E ≃ₗᵢ[ℝ] E) (b a) = b a from rfl,
    real_inner_self_eq_norm_sq, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hsum
  have heq : ε * (2 * (m : ℝ)) = ‖b a‖ ^ 2 - (m : ℝ) * C * ‖b a‖ :=
    div_mul_cancel₀ _ (by positivity)
  linarith

/-- Every cocycle for a mixing real Hilbert representation on a group of bounded
exponent is either a coboundary or metrically proper. -/
theorem bounded_or_proper [CompleteSpace E] {m : ℕ} (hm : 0 < m)
    (hexp : ∀ g : G, g ^ m = 1) (hmix : Mixing π) (hb : Cocycle π b) :
    IsInner π b ∨ Proper b := by
  by_cases hp : Proper b
  · exact Or.inr hp
  unfold Proper at hp
  push Not at hp
  obtain ⟨C, hC⟩ := hp
  exact Or.inl (bounded_inner hb (bounded_of_infinite_ball hb hmix hm hexp hC))

private theorem inner_norm_tendsto {v : E} (hm : Mixing π) (hv : ∀ g, b g = v - π g v) :
    Tendsto (fun g => ‖b g‖) cofinite (𝓝 (Real.sqrt 2 * ‖v‖)) := by
  have ht : Tendsto (fun g => ‖b g‖ ^ 2) cofinite (𝓝 (2 * ‖v‖ ^ 2)) := by
    have hc : Tendsto (fun _ : G => ‖v‖ ^ 2) cofinite (𝓝 (‖v‖ ^ 2)) := tendsto_const_nhds
    have hf := (hc.sub ((hm v v).const_mul 2)).add hc
    rw [show ‖v‖ ^ 2 - 2 * (0 : ℝ) + ‖v‖ ^ 2 = 2 * ‖v‖ ^ 2 by ring] at hf
    apply hf.congr'
    exact Eventually.of_forall fun g => by
      dsimp
      rw [hv, norm_sub_sq_real, real_inner_comm (π g v) v, LinearIsometryEquiv.norm_map]
  simpa only [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq (norm_nonneg _)]
    using ht.sqrt

private theorem inner_radius {v : E} (hm : Mixing π) (hv : ∀ g, b g = v - π g v)
    {C : ℝ} (hC : {g | ‖b g‖ ≤ C}.Infinite) : Real.sqrt 2 * ‖v‖ ≤ C := by
  by_contra! h
  have hf := eventually_cofinite.mp ((inner_norm_tendsto hm hv).eventually_const_lt h)
  exact hC (hf.subset fun g hg => not_lt_of_ge hg)

omit [Group G] in
private lemma three_edges (x y z : E) (D F : ℝ)
    (hx : ‖x‖ ^ 2 = D) (hy : ‖y‖ ^ 2 = D) (hz : ‖z‖ ^ 2 = D)
    (hxy : ‖x + y‖ ^ 2 = F) (hyz : ‖y + z‖ ^ 2 = F)
    (hxyz : ‖x + y + z‖ ^ 2 = F) (a : ℝ) :
    0 ≤ (1 + 2 * a) * F + (a ^ 2 - 2 * a) * D := by
  have he : ⟪x + y + z, y⟫ = F - D := by
    rw [inner_add_left, inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm y z]
    rw [norm_add_sq_real] at hxy hyz
    linarith
  have hs := sq_nonneg ‖x + y + z + a • y‖
  rw [norm_add_sq_real, hxyz, real_inner_smul_right, he, norm_smul, mul_pow, hy,
    Real.norm_eq_abs, sq_abs] at hs
  linarith

private theorem golden_energy {g : G} (hb : Cocycle π b) (hg : g ^ 5 = 1) :
    (3 - Real.sqrt 5) / 2 * ‖b g‖ ^ 2 ≤ ‖b (g ^ 2)‖ ^ 2 ∧
    ‖b (g ^ 2)‖ ^ 2 ≤ (3 + Real.sqrt 5) / 2 * ‖b g‖ ^ 2 := by
  let x := b g
  let y := π g x
  let z := π g y
  have he : x + y = b (g ^ 2) := by rw [pow_two, hb]
  have hf : y + z = π g (b (g ^ 2)) := by rw [← he, map_add]
  have ht : x + y + z = b (g ^ 3) := by
    rw [he, pow_succ g 2, hb, pow_two, map_mul]
    rfl
  have h1 : b 1 = 0 := cocycle_one hb
  have h3 : b (g ^ 3) = -π (g ^ 3) (b (g ^ 2)) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← hb, ← pow_add, hg, h1]
  have h := three_edges x y z (‖x‖ ^ 2) (‖b (g ^ 2)‖ ^ 2) rfl
    (by simp [y]) (by simp [z, y]) (by rw [he]) (by rw [hf, LinearIsometryEquiv.norm_map])
    (by rw [ht, h3, norm_neg, LinearIsometryEquiv.norm_map])
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 5 := by positivity
  change (3 - Real.sqrt 5) / 2 * ‖x‖ ^ 2 ≤ ‖b (g ^ 2)‖ ^ 2 ∧
    ‖b (g ^ 2)‖ ^ 2 ≤ (3 + Real.sqrt 5) / 2 * ‖x‖ ^ 2
  constructor
  · apply (mul_le_mul_iff_right₀ hp).mp
    linarith [h ((-1 + Real.sqrt 5) / 2), congrArg (· * ‖x‖ ^ 2) hs]
  · apply (mul_le_mul_iff_right₀ hp).mp
    linarith [h ((-1 - Real.sqrt 5) / 2), congrArg (· * ‖x‖ ^ 2) hs]

omit [Group G] in
private lemma three_vertices (x y z : E) (D F : ℝ)
    (hy : ‖y‖ = ‖x‖) (hz : ‖z‖ = ‖x‖)
    (hxy : ‖x - y‖ ^ 2 = D) (hyz : ‖y - z‖ ^ 2 = D)
    (hxz : ‖x - z‖ ^ 2 = F) (a : ℝ) :
    2 * a * D + F ≤ (2 + a) ^ 2 * ‖x‖ ^ 2 := by
  have he : ⟪x + z, y⟫ = 2 * ‖x‖ ^ 2 - D := by
    rw [inner_add_left, real_inner_comm y z]
    rw [norm_sub_sq_real, hy] at hxy
    rw [norm_sub_sq_real, hy, hz] at hyz
    linarith
  have hs := sq_nonneg ‖x + z + a • y‖
  rw [norm_add_sq_real, norm_add_sq_real, real_inner_smul_right, he, norm_smul, mul_pow, hy,
    Real.norm_eq_abs, sq_abs, hz] at hs
  rw [norm_sub_sq_real, hz] at hxz
  linarith

private theorem golden_point {g : G} (π : Rep G E) (v : E) (hg : g ^ 5 = 1) :
    ‖v - π g v‖ ^ 2 ≤ (5 + Real.sqrt 5) / 2 * ‖v‖ ^ 2 := by
  let c := fun s : G => v - π s v
  have hc : Cocycle π c := (coboundary π v).property
  have h := (golden_energy hc hg).1
  dsimp only [c] at h
  have he : ‖π g v - π (g ^ 2) v‖ = ‖v - π g v‖ := by
    rw [pow_two, map_mul]
    change ‖π g v - π g (π g v)‖ = _
    rw [← map_sub, LinearIsometryEquiv.norm_map]
  have htri := three_vertices v (π g v) (π (g ^ 2) v) (‖v - π g v‖ ^ 2)
    (‖v - π (g ^ 2) v‖ ^ 2) (by simp) (by simp) rfl (by rw [he]) rfl
    ((1 + Real.sqrt 5) / 2)
  have hp : 0 < (5 + Real.sqrt 5) / 2 := by positivity
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith

private theorem golden_uniform {g : G} (hm : Mixing π) (hi : IsInner π b)
    {C : ℝ} (hC : {h | ‖b h‖ ≤ C}.Infinite) (hg : g ^ 5 = 1) :
    4 * ‖b g‖ ^ 2 ≤ (5 + Real.sqrt 5) * C ^ 2 := by
  obtain ⟨v, hv⟩ := hi
  have hr := inner_radius hm hv hC
  have hs := pow_le_pow_left₀ (by positivity) hr 2
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at hs
  rw [hv]
  linarith [golden_point π v hg, mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ 5 + Real.sqrt 5)]

/-- At exponent five, an infinite sublevel set of radius `C` forces a mixing
cocycle to be inner and bounds all squared displacements by `(5 + √5) C² / 4`. -/
theorem sharp_five [CompleteSpace E] (hexp : ∀ g : G, g ^ 5 = 1)
    (hmix : Mixing π) (hb : Cocycle π b) {C : ℝ} (hC : {g | ‖b g‖ ≤ C}.Infinite) :
    IsInner π b ∧ ∀ g, 4 * ‖b g‖ ^ 2 ≤ (5 + Real.sqrt 5) * C ^ 2 := by
  have hi := bounded_inner hb (bounded_of_infinite_ball hb hmix (by decide : 0 < 5) hexp hC)
  exact ⟨hi, fun g => golden_uniform hmix hi hC (hexp g)⟩

end GroupBetti.Hilbert

end
