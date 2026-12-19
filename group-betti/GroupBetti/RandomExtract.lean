-- group-betti/GroupBetti/RandomExtract.lean
import GroupBetti.RandomEquiv

/-! # Fourier extraction under approximate returns
The second factor is fixed. The translated first factor returns in the
column norm, with a uniform operator bound. No uniformity of the return
times over the unit ball is used.
-/
noncomputable section
namespace GroupBetti.MW.VN
open Filter Finset Fourier
open scoped ENNReal Classical Topology lp InnerProductSpace
variable {G : Type*} [Group G] {N : VonNeumannAlgebra (V G)}
  {g : G} {a : Op G} {u : ℕ → G} {A : ℕ → Op G} {C : ℝ}

theorem translate_approx (ha : InLG a) (hA : ∀ n, InLG (A n))
    (ht : Tendsto (fun n => vec (A n)) atTop (𝓝 (vec a))) (u : ℕ → G) :
    Tendsto (fun n => ‖vec (translate (u n) (A n)) - vec (translate (u n) a)‖)
      atTop (𝓝 0) := by
  have hh (n) : ‖vec (translate (u n) (A n)) - vec (translate (u n) a)‖ =
      ‖vec (A n) - vec a‖ := by
    have h := vec_translate_norm ((hA n).sub ha) (u n)
    simp only [translate,mul_sub,sub_mul] at h
    exact h
  simp_rw [hh]
  simpa using (ht.sub (tendsto_const_nhds (x:=vec a))).norm

set_option maxHeartbeats 600000 in
theorem extract_return (hs : Standard N)
    (hu : Alternates u) (hv : Alternates (fun n => (u n)⁻¹))
    (ha : a ∈ N) (ha0 : vec a 1 = 0) (hag : vec a g ≠ 0)
    (hA : ∀ n, InLG (A n) ∧ translate (u n) (A n) ∈ N ∧ ‖A n‖ ≤ C)

    (ht : Tendsto (fun n => vec (A n)) atTop (𝓝 (vec a)))
    (hoff : ∀ h l, h ≠ 1 → l ≠ 1 → (h,l) ≠ (g,g) →
      Tendsto (fun n => prj N (pair (u n) g g) (pair (u n) h l)) atTop (𝓝 0)) :
    lhs g ∈ N := by
  let w n := pair (u n) g g
  let b n := prj N (w n)
  have hb (n) : ‖b n‖ ≤ 1 := prj_norm _ _
  have hb' (n) : Fourier.Bessel (b n) := bessel (hb n)
  have hlim := translate_approx (hs _ ha) (fun n => (hA n).1) ht u
  have hd : Tendsto (fun n => b n (pair (u n) g g)) atTop (𝓝 1) := by
    refine diagonal_rect (a:=vec a) (b:=fun n x => b n x) hu hoff hag ha0 ?_
    intro ε hε
    obtain ⟨E,F,hE,hF,hEF⟩ := rectangle_close (hs _ ha) g (ε:=ε/4) (by positivity)
    refine ⟨E,F,hE,hF,?_⟩
    filter_upwards [hlim.eventually (gt_mem_nhds (show (0:ℝ) < ε/4/(‖a‖+1) by positivity))]
      with n hn
    rw [rect_matrix]
    let U := translate (u n) (A n)
    let W := translate (u n) a
    have huN : U ∈ N := (hA n).2.1
    have hz : inner ℂ (vec (U * star a)) (b n - e (w n)) = 0 := by
      apply inner_eq_zero_symm.mpr
      rw [← neg_sub,inner_neg_left]
      exact neg_eq_zero.mpr (prj_orth _ _ _ (vec_mem
        (N.mul_mem huN (show star a ∈ N from star_mem ha))))

    rw [← sub_zero (inner ℂ _ _), ← hz, ← inner_sub_left]
    have h2 : ‖b n - e (w n)‖ ≤ 2 := (norm_sub_le _ _).trans (by
      rw [e_norm]; linarith [hb n])
    have h3 : ‖vec (U * star a) - vec (W * star a)‖ < ε/4 := by
      change ‖atOne (U * star a) - atOne (W * star a)‖ < _
      rw [← map_sub,← sub_mul]
      change ‖vec ((U-W)*star a)‖ < _
      have hW : InLG W := (hs a ha).translate (u n)
      apply lt_of_le_of_lt (mul_right_bound ((hs U huN).sub hW) (hs a ha))
      change ‖a‖ * ‖vec U - vec W‖ < _
      exact close_term (norm_nonneg a) (by positivity) hn
    rw [norm_sub_rev] at h3
    have H := dist_triangle (vec (translate (u n) (trunc a E) * star (trunc a F)))
      (vec (W * star a)) (vec (U * star a))
    simp only [dist_eq_norm] at H
    have H' := H.trans_lt (add_lt_add (hEF (u n)) h3)
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_mul H'.le h2 (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hh := product_limit (energy (vec a)) hv hb' hd
  let v n := jstar (star (translate (u n) (A n)) (b n))
  have hm (n) : v n ∈ space N := jstar_mem hs (op_space_mem
    (show star (translate (u n) (A n)) ∈ N from star_mem (hA n).2.1) (prj_mem _ _))
  have hnorm (n) : ‖v n‖ ≤ C := by
    unfold v
    rw [jstar_norm]
    refine ((star (translate (u n) (A n))).le_opNorm _).trans ?_
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint.norm_map]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hb n)).trans
      ((translate_op_le _ _).trans (hA n).2.2)

  have hmem : vec a g • e g ∈ space N := by
    refine mem_of_coordinates (columns N).isClosed_topologicalClosure hm hnorm ?_
    intro x
    have hc : Tendsto (fun n => v n x - Fourier.product (vec a) (b n) (u n) x)
        atTop (𝓝 0) := by
      apply squeeze_zero_norm (fun n => ?_) hlim
      unfold v
      rw [jstar_product (hs _ (hA n).2.1),product_inner (vec a) (b n) (u n) x
        (rt_apply x (b n)) ((hs _ ha).translate_apply (u n)),← inner_sub_right]
      refine (norm_inner_le_norm _ _).trans ?_
      rw [rt_norm]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb n)
    simpa only [sub_add_cancel,zero_add,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
      e_apply,mul_ite,mul_one,mul_zero] using hc.add (hh x)
  apply (lhs_mem_iff hs g).mpr
  simpa [smul_smul,hag] using (space N).smul_mem (vec a g)⁻¹ hmem
end GroupBetti.MW.VN
