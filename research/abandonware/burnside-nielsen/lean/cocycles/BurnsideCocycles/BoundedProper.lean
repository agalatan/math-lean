-- BurnsideCocycles/BoundedProper.lean
import BurnsideCocycles.Cyclic
import BurnsideCocycles.Fixed

noncomputable section
namespace Burnside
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
end Burnside
