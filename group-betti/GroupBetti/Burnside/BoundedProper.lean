-- group-betti/GroupBetti/Burnside/BoundedProper.lean
import GroupBetti.Statement.Hilbert

/-! # Fixed points for bounded Hilbert cocycles -/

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

end
