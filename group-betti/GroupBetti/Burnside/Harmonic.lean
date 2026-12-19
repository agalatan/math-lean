-- group-betti/GroupBetti/Burnside/Harmonic.lean
import GroupBetti.Burnside.Reduced

/-! # Uniqueness of harmonic representatives -/

noncomputable section

/-!
A harmonic cocycle in the closure of the coboundaries must be zero.
This identifies the harmonic representative from Reduced.lean uniquely.
-/

namespace GroupBetti.Burnside
open Filter
open scoped RealInnerProductSpace Topology

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {π : Rep G E} {b c : G → E} {S : Finset G}

theorem AlmostInner.sub (hb : AlmostInner π b) (hc : AlmostInner π c) :
    AlmostInner π (b-c) := by
  intro K ε hε
  obtain ⟨v, hv⟩ := hb K (ε/2) (half_pos hε)
  obtain ⟨w, hw⟩ := hc K (ε/2) (half_pos hε)
  refine ⟨v-w, fun g hg => ?_⟩
  rw [Pi.sub_apply, map_sub,
    show b g - c g - (v - w - (π g v - π g w)) =
       (b g - (v - π g v)) - (c g - (w - π g w)) by abel]
  exact lt_of_le_of_lt (norm_sub_le _ _) ((add_lt_add (hv g hg) (hw g hg)).trans_eq (add_halves ε))

private theorem inv_val (hb : Cocycle π b) (g : G) : b g⁻¹ = -(π g⁻¹ (b g)) := by
  have h1 := hb 1 1
  simp at h1
  exact eq_neg_of_add_eq_zero_left (by rw [← hb, inv_mul_cancel, h1])

/-- Orthogonality to every coboundary follows from harmonicity. -/
theorem harmonic_orthogonal (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hb : Cocycle π b) (h : ∑ s ∈ S, b s = 0) (v : E) :
    ∑ s ∈ S, ⟪v - π s v, b s⟫ = 0 := by
  have hi (s : G) : ⟪π s v, b s⟫ = -⟪v, b s⁻¹⟫ := by
    rw [inv_val hb, inner_neg_right, neg_neg, LinearIsometryEquiv.inner_map_eq_flip]
    rw [map_inv]
    rfl
  have hperm : ∑ s ∈ S, ⟪v, b s⁻¹⟫ = ∑ s ∈ S, ⟪v, b s⟫ :=
    Finset.sum_bij' (fun s _ => s⁻¹) (fun s _ => s⁻¹) hsym hsym
      (fun s _ => inv_inv s) (fun s _ => inv_inv s) (fun _ _ => rfl)
  simp_rw [inner_sub_left, hi, sub_neg_eq_add, Finset.sum_add_distrib, hperm, ← inner_sum,
    h, inner_zero_right, add_zero]

/-- A harmonic cocycle in the closure of the coboundaries is zero. -/
theorem harmonic_almostInner_zero (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hb : Cocycle π b) (h : ∑ s ∈ S, b s = 0) (ha : AlmostInner π b) :
    ∀ g, b g = 0 := by
  obtain ⟨u, _, hu, hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose v hv using fun n => ha S (u n) (hu n)
  have he (s : G) (hs : s ∈ S) :
      Tendsto (fun n => v n - π s (v n)) atTop (𝓝 (b s)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => norm_nonneg _) (fun n => ?_)
    rw [norm_sub_rev]
    exact (hv n s hs).le
  have hz : ∑ s ∈ S, ⟪b s, b s⟫ = 0 := by
    have hh := tendsto_finsetSum S (fun s hs =>
      (he s hs).inner (𝕜 := ℝ) (tendsto_const_nhds (x := b s)))
    simp_rw [harmonic_orthogonal hsym hb h] at hh
    exact tendsto_nhds_unique hh tendsto_const_nhds
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => real_inner_self_nonneg)).mp hz
  intro g
  have hg : g ∈ Subgroup.closure (S : Set G) := by rw [hgen]; exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem g hs => exact inner_self_eq_zero.mp (hzero g hs)
  | one => simpa using hb 1 1
  | mul x y _ _ hx hy => rw [hb, hx, hy, map_zero, add_zero]
  | inv x _ hx => rw [inv_val hb, hx, map_zero, neg_zero]

/-- Exactly one harmonic cocycle in each reduced cohomology class. -/
theorem existsUnique_harmonic [CompleteSpace E] (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hb : Cocycle π b) :
    ∃! c : G → E, Cocycle π c ∧ ∑ s ∈ S, c s = 0 ∧ AlmostInner π (b-c) := by
  obtain ⟨c, hc, hsc, hac⟩ := exists_harmonic S hsym hgen hb
  refine ⟨c, ⟨hc, hsc, hac⟩, ?_⟩
  rintro d ⟨hd, hsd, had⟩
  have hdc : Cocycle π (d-c) := by
    intro g k
    simp only [Pi.sub_apply, hd g k, hc g k, map_sub]
    abel
  have hsa : ∑ s ∈ S, (d-c) s = 0 := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, hsd, hsc, sub_self]
  have ha := hac.sub had
  rw [sub_sub_sub_cancel_left] at ha
  exact sub_eq_zero.mp (funext (harmonic_almostInner_zero S hsym hgen hdc hsa ha))

end GroupBetti.Burnside

end
