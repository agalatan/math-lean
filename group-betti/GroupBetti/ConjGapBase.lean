-- group-betti/GroupBetti/ConjGapBase.lean
import GroupBetti.BoundedExponent

/-! # Harmonic cocycles, mixing and bounded conjugacy expansions

The lower bound for the summed inner products comes from mixing. For
the upper bound we compare each conjugate of B with a single common
superset, the union of those conjugates. The sum over that superset
then vanishes exactly by harmonicity.
-/

namespace GroupBetti.Burnside
open Filter Finset
open scoped RealInnerProductSpace lp Topology

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset G} {π : Rep G E} {b : G → E}

/-- Generator energy detects a nonzero cocycle. -/
theorem conj_energy_pos (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hb : Cocycle π b) (hne : ∃ g, b g ≠ 0) : 0 < ∑ s ∈ S, ‖b s‖^2 := by
  have hex : ∃ s ∈ S, b s ≠ 0 := by
    by_contra! h
    obtain ⟨g,hg⟩ := hne
    apply hg
    clear hg
    have hg' : g ∈ Subgroup.closure (S : Set G) := by rw [hgen]; exact Subgroup.mem_top _
    induction hg' using Subgroup.closure_induction with
    | mem g hg => exact h _ hg
    | one => exact cocycle_one hb
    | mul u v _ _ hu hv => rw [hb,hu,hv,map_zero,add_zero]
    | inv u _ hu =>
      have h' := hb u⁻¹ u
      rw [inv_mul_cancel,cocycle_one hb,hu,map_zero,add_zero] at h'
      exact h'.symm
  obtain ⟨s,hs,hn⟩ := hex
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨s,hs,pow_pos (norm_pos_iff.mpr hn) _⟩

private theorem conj_identity (hb : Cocycle π b) (s x : G) :
    b (s*x*s⁻¹) = b s + π s (b x) - π (s*x*s⁻¹) (b s) := by
  have h := hb (s*x*s⁻¹) s
  rw [inv_mul_cancel_right, hb s x] at h
  exact eq_sub_of_add_eq h.symm

/-- Uniform two-sided defect of the norm under conjugation. -/
theorem conj_norm_control (h1 : 1 ∈ S) (hb : Cocycle π b) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ s ∈ S, ∀ x, |‖b (s*x*s⁻¹)‖ - ‖b x‖| ≤ D := by
  obtain ⟨r, _, hr⟩ := S.exists_max_image (fun s => ‖b s‖) ⟨1,h1⟩
  refine ⟨1+2*‖b r‖, by simp, fun s hs x => ?_⟩
  have h := abs_norm_sub_norm_le (b (s*x*s⁻¹)) (π s (b x))
  rw [(π s).norm_map] at h
  refine h.trans ?_
  rw [conj_identity hb, show b s + π s (b x) - π (s*x*s⁻¹) (b s) - π s (b x) =
    b s - π (s*x*s⁻¹) (b s) by abel]
  apply (norm_sub_le _ _).trans
  rw [LinearIsometryEquiv.norm_map]
  linarith [hr s hs]

/-- At each x the harmonic pairing is exactly energy minus correlation. -/
theorem conj_pairing_identity (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hb : Cocycle π b)
    (hh : ∑ s ∈ S, b s = 0) (x : G) :
    ∑ s ∈ S, ⟪b (s*x*s⁻¹), b s⟫ =
      (∑ s ∈ S, ‖b s‖^2) - ∑ s ∈ S, ⟪π (s*x*s⁻¹) (b s), b s⟫ := by
  have hz := harmonic_orthogonal hsym hb hh (b x)
  simp_rw [inner_sub_left, sum_sub_distrib, ← inner_sum, hh, inner_zero_right] at hz
  simp_rw [conj_identity hb, inner_sub_left, inner_add_left, real_inner_self_eq_norm_sq,
    sum_sub_distrib, sum_add_distrib]
  linarith

/-- A positive pointwise lower bound off a finite set. -/
theorem conj_pairing_positive (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (hm : Mixing π) (hb : Cocycle π b)
    (hh : ∑ s ∈ S, b s = 0) (hne : ∃ g, b g ≠ 0) :
    ∃ K : Finset G, ∃ e : ℝ, 0 < e ∧
      ∀ x ∉ K, e ≤ ∑ s ∈ S, ⟪b (s*x*s⁻¹), b s⟫ := by
  let e := (∑ s ∈ S, ‖b s‖^2)/2
  have he : 0 < e := half_pos (conj_energy_pos hgen hb hne)
  have ht : Tendsto (fun x : G => ∑ s ∈ S, ⟪π (s*x*s⁻¹) (b s), b s⟫)
      cofinite (𝓝 0) := by
    have h (s : G) : Function.Injective (fun x : G => s*x*s⁻¹) :=
      fun _ _ he => mul_left_cancel (mul_right_cancel he)
    simpa only [sum_const_zero] using
      (tendsto_finsetSum (f := fun s x => ⟪π (s*x*s⁻¹) (b s), b s⟫)
        (a := fun _ => (0:ℝ)) S (fun s _ =>
        (hm (b s) (b s)).comp (h s).tendsto_cofinite))
  have hf := eventually_cofinite.mp (ht.eventually_le_const he)
  refine ⟨hf.toFinset,e,he,fun x hx => ?_⟩
  rw [conj_pairing_identity hsym hb hh]
  have hx' := not_not.mp (mt hf.mem_toFinset.mpr hx)
  change (∑ s ∈ S, ⟪π (s*x*s⁻¹) (b s), b s⟫) ≤ e at hx'
  unfold e at *
  linarith

variable [DecidableEq G]

/-- Comparing all translates with the same superset saves a factor two. -/
theorem conj_pairing_upper (hh : ∑ s ∈ S, b s = 0) (B : Finset G)
    {U : ℝ} (hU : ∀ y ∈ conjSet S B, ‖b y‖ ≤ U) :
    (∑ x ∈ B, ∑ s ∈ S, ⟪b (s*x*s⁻¹), b s⟫) ≤
      U * (((conjSet S B).card:ℝ) - (B.card:ℝ)) * ∑ s ∈ S, ‖b s‖ := by
  let F := conjSet S B
  have hz : (∑ s ∈ S, ∑ y ∈ F, ⟪b y, b s⟫) = 0 := by
    rw [sum_comm]
    simp_rw [← inner_sum, hh, inner_zero_right, sum_const_zero]
  rw [sum_comm, ← sub_zero (∑ s ∈ S, ∑ x ∈ B, ⟪b (s*x*s⁻¹), b s⟫),
    ← hz, ← sum_sub_distrib, mul_sum]
  apply sum_le_sum
  intro s hs
  let f := fun x => s*x*s⁻¹
  have hi : Function.Injective f := fun _ _ he => mul_left_cancel (mul_right_cancel he)
  have hsub : B.image f ⊆ F :=
    subset_biUnion_of_mem (fun s => B.image fun x => s*x*s⁻¹) hs
  have hc : ((F \ B.image f).card : ℝ) = (F.card:ℝ) - (B.card:ℝ) := by
    rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub), card_image_of_injective B hi]
  have h : (∑ y ∈ F \ B.image f, -⟪b y, b s⟫) ≤
      (F \ B.image f).card • (U * ‖b s‖) :=
    sum_le_card_nsmul _ _ _ fun y hy =>
      (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hU y (mem_sdiff.mp hy).1) (norm_nonneg _)))
  rw [nsmul_eq_mul,hc,sum_neg_distrib] at h
  have hsum := sum_sdiff (f:=fun y => ⟪b y,b s⟫) hsub
  change (∑ x ∈ B, ⟪b (f x), b s⟫) - _ ≤ _
  rw [← sum_image (f:=fun y => ⟪b y,b s⟫) hi.injOn, ← hsum, mul_comm U, mul_assoc]
  linarith

theorem conj_pairing_bound {D e : ℝ} {K : Finset G}
    (hf : ∀ s ∈ S, ∀ x, |‖b (s*x*s⁻¹)‖ - ‖b x‖| ≤ D) (hh : ∑ s ∈ S, b s = 0)
    (he : ∀ x ∉ K, e ≤ ∑ s ∈ S, ⟪b (s*x*s⁻¹), b s⟫)
    (R : ℝ) (B : Finset G) (hk : ∀ x ∈ B, x ∉ K) (hr : ∀ x ∈ B, ‖b x‖ ≤ R) :
    e * (B.card:ℝ) ≤
      (R+D) * (((conjSet S B).card:ℝ) - (B.card:ℝ)) * ∑ s ∈ S, ‖b s‖ := by
  have hu : ∀ y ∈ conjSet S B, ‖b y‖ ≤ R+D := by
    intro y hy
    obtain ⟨s, hs, x, hx, rfl⟩ := mem_conjSet.mp hy
    linarith [(abs_le.mp (hf s hs x)).2, hr x hx]
  refine le_trans ?_ (conj_pairing_upper hh B hu)
  have h := sum_le_sum (s:=B) (fun x hx => he x (hk x hx))
  simpa only [sum_const, nsmul_eq_mul, mul_comm e] using h

end GroupBetti.Burnside
