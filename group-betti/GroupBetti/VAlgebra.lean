-- group-betti/GroupBetti/VAlgebra.lean
import GroupBetti.VBase

/-! Elementary matrix coefficients, adjoints, and translates of the
standard group representation. No countability assumptions are used. -/
noncomputable section
namespace GroupBetti.MW.VN
open scoped lp ENNReal Classical ComplexConjugate InnerProductSpace
variable {G : Type*} [Group G] {a b : Op G}

omit [Group G] in
theorem e_apply (g h : G) : e g h = if h = g then 1 else 0 := by
  simp only [e,lp.single_apply,Pi.single_apply]

omit [Group G] in
theorem inner_e (g : G) (v : V G) : ⟪e g,v⟫_ℂ = v g := by
  simp [e,lp.inner_single_left,RCLike.inner_apply]

omit [Group G] in
theorem star_e_apply (a : Op G) (g x : G) :
    star a (e g) x = conj (a (e x) g) := by
  rw [← inner_e x,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  simp [e,lp.inner_single_right,RCLike.inner_apply]

omit [Group G] in
theorem op_ext (h : ∀ g, a (e g) = b (e g)) : a = b := by
  apply star_injective
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext x
  rw [← inner_e x,← inner_e x,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right,h]

theorem InLG.star_apply (ha : InLG a) (x : G) : vec (Star.star a) x = conj (vec a x⁻¹) := by
  rw [vec,star_e_apply,ha,one_mul]

theorem InLG.star (ha : InLG a) : InLG (star a) := by
  intro g h
  rw [star_e_apply,ha,ha.star_apply,mul_inv_rev,inv_inv]

theorem InLG.norm_e (ha : InLG a) (g : G) : ‖a (e g)‖ = ‖vec a‖ := by
  have hp : 0 < (2:ℝ≥0∞).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow hp,lp.norm_eq_tsum_rpow hp]
  refine congrArg (fun t : ℝ => t ^ (1 / (2:ℝ≥0∞).toReal)) ?_
  refine Eq.trans (tsum_congr ?_) ((Equiv.mulRight g⁻¹).tsum_eq
    (fun x => ‖vec a x‖^(2:ℝ≥0∞).toReal))
  intro i
  exact congrArg (fun z : ℂ => ‖z‖ ^ (2:ℝ≥0∞).toReal) (ha g i)

theorem InLG.star_norm (ha : InLG a) : ‖vec (Star.star a)‖ = ‖vec a‖ := by
  have hp : 0 < (2:ℝ≥0∞).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow hp,lp.norm_eq_tsum_rpow hp]
  refine congrArg (fun t : ℝ => t ^ (1 / (2:ℝ≥0∞).toReal)) ?_
  refine Eq.trans (tsum_congr ?_) ((Equiv.inv G).tsum_eq
    (fun x => ‖vec a x‖^(2:ℝ≥0∞).toReal))
  intro i
  exact congrArg (fun z : ℝ => z ^ (2:ℝ≥0∞).toReal)
    ((congrArg norm (ha.star_apply i)).trans (Complex.norm_conj _))

theorem column_norm (g : G) (ha : InLG a) : ‖a (e g)‖ = ‖vec a‖ := ha.norm_e g
theorem adj_column_norm (g : G) (ha : InLG a) : ‖(star a) (e g)‖ = ‖vec a‖ :=
  (ha.star.norm_e g).trans ha.star_norm

theorem lhs_e (g h : G) : lhs g (e h) = e (g*h) := by
  apply lp.ext
  funext x
  simp only [lhs_apply,e_apply,inv_mul_eq_iff_eq_mul]

theorem vec_lhs (g : G) : vec (lhs g) = e g := by rw [vec,lhs_e,mul_one]

theorem lhs_inLG (g : G) : InLG (lhs g) := by
  intro x y
  simp only [lhs_e,vec_lhs,e_apply,mul_inv_eq_iff_eq_mul]

theorem lhs_mul (g h : G) : lhs g * lhs h = lhs (g*h) := by
  apply op_ext
  intro x
  rw [mul_apply_eq_comp,lhs_e,lhs_e,lhs_e,mul_assoc]

theorem lhs_one : lhs (1:G) = 1 := by
  apply op_ext
  intro x
  rw [lhs_e,one_mul,one_apply_eq_self]

theorem lhs_star (g : G) : star (lhs g) = lhs g⁻¹ := by
  apply op_ext
  intro x
  apply lp.ext
  funext y
  simp only [star_e_apply,lhs_e,e_apply,eq_inv_mul_iff_mul_eq]
  by_cases h : x = g*y <;> simp [h,eq_comm]

theorem InLG.sub (ha : InLG a) (hb : InLG b) : InLG (a - b) := by
  intro g h
  change a (e g) h - b (e g) h = vec a (h*g⁻¹) - vec b (h*g⁻¹)
  rw [ha,hb]

theorem InLG.translate_apply (ha : InLG a) (u x : G) :
    vec (translate u a) x = vec a (u⁻¹*x*u) := by
  rw [vec,translate,mul_apply_eq_comp,mul_apply_eq_comp,lhs_e,
    mul_one,lhs_apply,ha,inv_inv]

omit [Group G] in
theorem op_coefficient (a : Op G) (v : V G) (x : G) :
    a v x = ⟪star a (e x),v⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,inner_e]

theorem InLG.mul (ha : InLG a) (hb : InLG b) : InLG (a*b) := by
  intro g h
  change a (b (e g)) h = a (b (e 1)) (h*g⁻¹)
  rw [op_coefficient,op_coefficient a (b (e 1)),lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine Eq.trans (tsum_congr ?_) ((Equiv.mulRight g⁻¹).tsum_eq
    (fun z => ⟪Star.star a (e (h*g⁻¹)) z, b (e 1) z⟫_ℂ))
  intro z
  change ⟪Star.star a (e h) z,b (e g) z⟫_ℂ =
    ⟪Star.star a (e (h*g⁻¹)) (z*g⁻¹), b (e 1) (z*g⁻¹)⟫_ℂ
  rw [ha.star,ha.star,hb,hb,mul_inv_rev,inv_inv,← mul_assoc,inv_mul_cancel_right,
    inv_one,mul_one]

theorem InLG.translate (ha : InLG a) (u : G) : InLG (MW.VN.translate u a) :=
  ((lhs_inLG u).mul ha).mul (lhs_inLG u⁻¹)

end GroupBetti.MW.VN
