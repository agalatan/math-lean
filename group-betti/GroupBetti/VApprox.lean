-- group-betti/GroupBetti/VApprox.lean
import GroupBetti.VAlgebra

/-! # Rectangular approximation of the trace identity

The two truncation radii are chosen in sequence. Only a fixed operator
and its first finite truncation need operator norm bounds.
-/
noncomputable section
namespace GroupBetti.MW.VN
open Filter Finset
open scoped lp Classical Topology ComplexInnerProductSpace
variable {G : Type*} [Group G] {a b : Op G}

theorem lhs_isometry (g : G) (v : V G) : ‖lhs g v‖ = ‖v‖ :=
  (Burnside.leftRegular G ℂ g).norm_map v

theorem translate_op_le (a : Op G) (u : G) : ‖translate u a‖ ≤ ‖a‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
  intro v
  simp only [translate,mul_apply_eq_comp,lhs_isometry]
  simpa only [lhs_isometry] using a.le_opNorm (lhs u⁻¹ v)

theorem vec_translate_norm (ha : InLG a) (u : G) : ‖vec (translate u a)‖ = ‖vec a‖ := by
  simp only [vec,translate,mul_apply_eq_comp,lhs_isometry,lhs_e,mul_one]
  exact ha.norm_e _

theorem trunc_column (a : Op G) (E : Finset G) :
    vec (trunc a E) = ∑ x ∈ E, lp.single (E := fun _ : G => ℂ) 2 x (vec a x) := by
  simp only [vec,trunc,_root_.sum_apply,_root_.smul_apply,
    lhs_e,mul_one]
  apply sum_congr rfl
  intro x _
  unfold e; rw [← lp.single_smul, smul_eq_mul, mul_one]

theorem trunc_close (a : Op G) (g : G) {ε : ℝ} (he : 0 < ε) :
    ∃ E : Finset G, g ∈ E ∧ ‖vec (trunc a E) - vec a‖ < ε := by
  have ht : Tendsto (fun E : Finset G => vec (trunc a E)) atTop (𝓝 (vec a)) := by
    simp only [trunc_column]
    exact lp.hasSum_single ENNReal.ofNat_ne_top _
  obtain ⟨E,hE,h⟩ := ((eventually_ge_atTop ({g} : Finset G)).and
    (Metric.tendsto_nhds.mp ht ε he)).exists
  exact ⟨E,hE (mem_singleton_self _),by rwa [dist_eq_norm] at h⟩


theorem in_trunc (a : Op G) (E : Finset G) : InLG (trunc a E) := by
  intro g h
  simp only [vec,trunc,_root_.sum_apply,_root_.smul_apply,
    lp.coeFn_sum,lp.coeFn_smul,Finset.sum_apply,Pi.smul_apply]
  apply sum_congr rfl
  intro x _
  rw [lhs_inLG x g h]
  rfl

theorem mul_right_bound (ha : InLG a) (hb : InLG b) :
    ‖vec (a * star b)‖ ≤ ‖b‖ * ‖vec a‖ := by
  rw [← (ha.mul hb.star).star_norm,star_mul,star_star,← ha.star_norm]
  exact b.le_opNorm _

theorem mul_left_bound (a : Op G) (hb : InLG b) :
    ‖vec (a * star b)‖ ≤ ‖a‖ * ‖vec b‖ := by
  rw [← hb.star_norm]
  exact a.le_opNorm _

theorem close_term {x : ℝ} (hx : 0 ≤ x) {ε y : ℝ} (he : 0 < ε)
    (hy : y < ε/(x+1)) : x*y < ε := by
  have hh := (lt_div_iff₀ (by positivity)).mp hy
  by_cases h : 0 ≤ y
  · linarith
  · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hx (by linarith)) he


theorem rectangle_close (ha : InLG a) (g : G) {ε : ℝ} (he : 0 < ε) :
    ∃ E F : Finset G, g ∈ E ∧ g ∈ F ∧ ∀ u : G,
      ‖vec (translate u (trunc a E) * star (trunc a F)) -
        vec (translate u a * star a)‖ < ε := by
  obtain ⟨E,hE,hE'⟩ := trunc_close a g (ε := ε/2 / (‖a‖+1)) (by positivity)
  obtain ⟨F,hF,hF'⟩ := trunc_close a g (ε := ε/2 / (‖trunc a E‖+1)) (by positivity)
  refine ⟨E,F,hE,hF,fun u => ?_⟩
  let c := trunc a E
  let d := trunc a F
  have hc : InLG c := in_trunc a _
  have hd : InLG d := in_trunc a _
  have hleft : ‖vec (translate u c * star (d-a))‖ < ε/2 := by
    refine (mul_left_bound _ (hd.sub ha)).trans_lt ?_
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (translate_op_le c u) (norm_nonneg _))
      (close_term (norm_nonneg c) (by positivity) hF')
  have hright : ‖vec (translate u (c-a) * star a)‖ < ε/2 := by
    apply lt_of_le_of_lt (mul_right_bound ((hc.sub ha).translate u) ha)
    rw [vec_translate_norm (hc.sub ha)]
    exact close_term (norm_nonneg _) (by positivity) hE'
  have hid : translate u c * star d - translate u a * star a =
      translate u c * star (d-a) + translate u (c-a) * star a := by
    have hstar : star (d-a) = star d - star a := by
      simp only [ContinuousLinearMap.star_eq_adjoint,map_sub]
    rw [hstar]
    simp only [translate,mul_sub,sub_mul]
    abel
  change ‖atOne (translate u c * star d) - atOne (translate u a * star a)‖ < ε
  rw [← map_sub,hid,map_add]
  exact (norm_add_le _ _).trans_lt ((add_lt_add hleft hright).trans_eq (add_halves ε))
end GroupBetti.MW.VN
