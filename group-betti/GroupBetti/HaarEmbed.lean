-- group-betti/GroupBetti/HaarEmbed.lean
import GroupBetti.VAlgebra
import GroupBetti.VSupport

/-! # The standard inclusion of group von Neumann algebras

A right coset of the image of `i` carries a copy of the regular
representation of `G`. We act by the same operator on every copy,
choosing the identity as the representative of the distinguished coset.
-/

noncomputable section
namespace GroupBetti.MW.VN
open scoped Classical ENNReal lp
variable {G H : Type*} [Group G] [Group H] (i : G →* H) (hi : Function.Injective i)

private abbrev Cosets := Quotient (QuotientGroup.rightRel i.range)

private def coset (x : H) : Cosets i := Quotient.mk _ x

private def rep (q : Cosets i) : H := if q = coset i 1 then 1 else q.out

private theorem coset_rep (q : Cosets i) : coset i (rep i q) = q := by
  by_cases h : q = coset i 1
  · rw [rep,ite_eq_left h,h]
  · rw [rep,ite_eq_right h]
    exact q.out_eq

private theorem coset_mul (x : G) (y : H) : coset i (i x * y) = coset i y := by
  symm
  apply Quotient.sound
  exact (QuotientGroup.rightRel_apply).mpr ⟨x, (mul_inv_cancel_right _ _).symm⟩

private def blocks (hi : Function.Injective i) : Cosets i × G ≃ H :=
  Equiv.ofBijective (fun p => i p.2 * rep i p.1) (by
    constructor
    · rintro ⟨q,x⟩ ⟨r,y⟩ h
      change i x * rep i q = i y * rep i r at h
      have e := congrArg (coset i) h
      rw [coset_mul,coset_mul,coset_rep,coset_rep] at e
      subst r
      exact Prod.ext rfl (hi (mul_right_cancel h))
    · intro y
      have h : QuotientGroup.rightRel i.range (rep i (coset i y)) y :=
        Quotient.exact (coset_rep i (coset i y))
      obtain ⟨x,hx⟩ := QuotientGroup.rightRel_apply.mp h
      exact ⟨(coset i y,x), (eq_mul_inv_iff_mul_eq.mp hx)⟩)

private theorem blocks_apply (q : Cosets i) (x : G) :
    blocks i hi (q,x) = i x * rep i q := rfl

private theorem squareSum {I : Type*} (v : V I) :
    HasSum (fun x => ‖v x‖ ^ 2) (‖v‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) v

private theorem splitSum (f : H → ℂ) (w : Cosets i → V G)
    (hf : ∀ q x, f (blocks i hi (q,x)) = w q x) (t : ℝ) :
    HasSum (fun x => ‖f x‖ ^ 2) t ↔ HasSum (fun q => ‖w q‖ ^ 2) t := by
  let F : Cosets i × G → ℝ := fun p => ‖f (blocks i hi p)‖ ^ 2
  have hh (q : Cosets i) : HasSum (fun x => F (q,x)) (‖w q‖ ^ 2) := by
    simp only [F,hf]
    exact squareSum _
  rw [← (blocks i hi).hasSum_iff]
  change HasSum F t ↔ _
  refine ⟨fun h => h.prod_fiberwise hh,fun h => ?_⟩
  have hs : Summable F := by
    refine (summable_prod_of_nonneg (show 0 ≤ F from fun _ => sq_nonneg _)).mpr
      ⟨fun q => (hh q).summable,?_⟩
    simp_rw [fun q => (hh q).tsum_eq]
    exact h.summable
  rw [← (hs.hasSum.prod_fiberwise hh).unique h]
  exact hs.hasSum

private def slice (hi : Function.Injective i) (v : V H) (q : Cosets i) : V G :=
  ⟨fun x => v (blocks i hi (q,x)), memℓp_gen (((lp.memℓp v).summable (by norm_num)).comp_injective
    (show Function.Injective (fun x => blocks i hi (q,x)) from fun _ _ h =>
      congrArg Prod.snd ((blocks i hi).injective h)))⟩

private theorem slices (v : V H) : HasSum (fun q => ‖slice i hi v q‖ ^ 2) (‖v‖ ^ 2) :=
  (splitSum i hi v (slice i hi v) (fun _ _ => rfl) _).mp (squareSum v)

private def act (hi : Function.Injective i) (a : Op G) (v : V H) (y : H) : ℂ :=
  a (slice i hi v ((blocks i hi).symm y).1) ((blocks i hi).symm y).2

private theorem act_apply (a : Op G) (v : V H) (q : Cosets i) (x : G) :
    act i hi a v (blocks i hi (q,x)) = a (slice i hi v q) x := by
  simp only [act,Equiv.symm_apply_apply]

private theorem act_bound (a : Op G) (v : V H) :
    ∃ t ≤ (‖a‖ * ‖v‖) ^ 2, HasSum (fun y => ‖act i hi a v y‖ ^ 2) t := by
  let w := fun q => a (slice i hi v q)
  have he (q : Cosets i) : ‖w q‖ ^ 2 ≤ ‖a‖ ^ 2 * ‖slice i hi v q‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (a.le_opNorm _) _
  have hs := (slices i hi v).mul_left (‖a‖ ^ 2)
  have ht := Summable.of_nonneg_of_le (fun q => sq_nonneg ‖w q‖) he hs.summable
  refine ⟨_,?_,(splitSum i hi _ w (act_apply i hi a v) _).mpr ht.hasSum⟩
  rw [mul_pow,← hs.tsum_eq]
  exact ht.tsum_le_tsum he hs.summable

private def liftVec (hi : Function.Injective i) (a : Op G) (v : V H) : V H :=
  ⟨act i hi a v, (memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)).mpr (by
    simp only [ENNReal.toReal_ofNat,Real.rpow_two]
    exact (act_bound i hi a v).choose_spec.2.summable)⟩

/-- The diagonal amplification along the right cosets of the image. -/
def liftOp (hi : Function.Injective i) (a : Op G) : Op H := by
  let L : V H →ₗ[ℂ] V H := {
    toFun := liftVec i hi a
    map_add' := by
      intro v w
      apply lp.ext
      funext y
      change act i hi a (v+w) y = act i hi a v y + act i hi a w y
      have h (q : Cosets i) : slice i hi (v+w) q = slice i hi v q + slice i hi w q := rfl
      simp only [act,h,map_add,lp.coeFn_add,Pi.add_apply]
    map_smul' := by
      intro c v
      apply lp.ext
      funext y
      change act i hi a (c • v) y = c • act i hi a v y
      have h (q : Cosets i) : slice i hi (c • v) q = c • slice i hi v q := rfl
      simp only [act,h,map_smul,lp.coeFn_smul,Pi.smul_apply] }
  refine L.mkContinuous ‖a‖ ?_
  intro v
  obtain ⟨t,ht,hs⟩ := act_bound i hi a v
  have h : ‖L v‖ ^ 2 = t := (squareSum (L v)).unique hs
  exact le_of_sq_le_sq (h.trans_le ht) (by positivity)

private theorem on_block (a : Op G) (v : V H) (q : Cosets i) (x : G) :
    liftOp i hi a v (blocks i hi (q,x)) = a (slice i hi v q) x :=
  act_apply i hi a v q x

private theorem on_slice (a : Op G) (v : V H) (q : Cosets i) :
    slice i hi (liftOp i hi a v) q = a (slice i hi v q) := by
  apply lp.ext
  exact funext (on_block i hi a v q)

private theorem slice_e (q r : Cosets i) (x : G) :
    slice i hi (e (blocks i hi (r,x))) q = if q = r then e x else 0 := by
  apply lp.ext
  funext y
  change e (blocks i hi (r,x)) (blocks i hi (q,y)) = _
  by_cases h : q = r <;> simp [e_apply,h]

private theorem matrix (a : Op G) (q r : Cosets i) (x y : G) :
    liftOp i hi a (e (blocks i hi (r,y))) (blocks i hi (q,x)) =
      if q = r then a (e y) x else 0 := by
  rw [on_block,slice_e]
  split <;> simp

private theorem first_block (x : G) : blocks i hi (coset i 1,x) = i x := by
  simp [blocks_apply,rep]

private theorem slice_one (q : Cosets i) :
    slice i hi (e 1) q = if q = coset i 1 then e 1 else 0 := by
  simpa only [first_block,map_one] using slice_e i hi q (coset i 1) 1

theorem liftOp_vec (a : Op G) (x : G) : vec (liftOp i hi a) (i x) = vec a x := by
  rw [vec,← first_block i hi x,on_block,slice_one,ite_eq_left rfl]
  rfl

theorem liftOp_support (a : Op G) (x : H) (hx : vec (liftOp i hi a) x ≠ 0) :
    x ∈ i.range := by
  obtain ⟨⟨q,y⟩,rfl⟩ := (blocks i hi).surjective x
  by_cases h : q = coset i 1
  · subst q
    exact ⟨y,(first_block i hi y).symm⟩
  rw [vec,on_block,slice_one,ite_eq_right h,map_zero] at hx
  exact (hx rfl).elim

theorem liftOp_norm (a : Op G) : ‖vec (liftOp i hi a)‖ = ‖vec a‖ := by
  have he := (slices i hi (vec (liftOp i hi a))).tsum_eq
  rw [tsum_eq_single (coset i 1)] at he
  · rw [vec,on_slice,slice_one,ite_eq_left rfl] at he
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he.symm
  · intro q hq
    rw [vec,on_slice,slice_one,ite_eq_right hq,map_zero]
    simp

theorem liftOp_inLG {a : Op G} (ha : InLG a) : InLG (liftOp i hi a) := by
  intro u v
  obtain ⟨⟨r,y⟩,rfl⟩ := (blocks i hi).surjective u
  obtain ⟨⟨q,x⟩,rfl⟩ := (blocks i hi).surjective v
  rw [matrix]
  split
  · next h =>
      subst r
      rw [blocks_apply,blocks_apply,mul_inv_rev,← mul_assoc,mul_inv_cancel_right,
        ← map_inv,← map_mul,liftOp_vec, ha]
  · next h =>
      symm
      by_contra hn
      have hh := liftOp_support i hi a _ hn
      apply h
      have e : coset i (blocks i hi (r,y)) = coset i (blocks i hi (q,x)) :=
        Quotient.sound (QuotientGroup.rightRel_apply.mpr hh)
      rw [blocks_apply,blocks_apply,coset_mul,coset_mul,coset_rep,coset_rep] at e
      exact e.symm

theorem liftOp_lhs (g : G) : liftOp i hi (lhs g) = lhs (i g) := by
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext y
  obtain ⟨⟨q,x⟩,rfl⟩ := (blocks i hi).surjective y
  rw [on_block,lhs_apply,lhs_apply]
  change v (blocks i hi (q,g⁻¹*x)) = _
  simp [blocks_apply,mul_assoc]

private theorem lift_one : liftOp i hi 1 = 1 := by
  simpa only [map_one,lhs_one] using liftOp_lhs i hi 1

/-- The diagonal amplification respects products and the adjoint. -/
def liftHom (hi : Function.Injective i) : Op G →⋆ₐ[ℂ] Op H where
  toFun := liftOp i hi
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    rfl
  map_add' a b := by
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    rfl
  map_one' := lift_one i hi
  map_mul' a b := by
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext y
    obtain ⟨⟨q,x⟩,rfl⟩ := (blocks i hi).surjective y
    rw [mul_apply_eq_comp,on_block,on_block,on_slice]
    rfl
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,← lift_one i hi]
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    rfl
  map_star' a := by
    apply op_ext
    intro u
    apply lp.ext
    funext v
    obtain ⟨⟨r,y⟩,rfl⟩ := (blocks i hi).surjective u
    obtain ⟨⟨q,x⟩,rfl⟩ := (blocks i hi).surjective v
    rw [matrix,star_e_apply,star_e_apply,matrix]
    by_cases h : q = r <;> simp [h, Ne.symm]

/-- Compression to the coset containing the identity recovers all entries. -/
theorem liftHom_injective : Function.Injective (liftHom i hi) := by
  intro a b hab
  apply op_ext
  intro y
  apply lp.ext
  funext x
  let q := coset i 1
  have he := congrArg (fun T : Op H => T (e (blocks i hi (q,y))) (blocks i hi (q,x))) hab
  change liftOp i hi a (e (blocks i hi (q,y))) (blocks i hi (q,x)) =
    liftOp i hi b (e (blocks i hi (q,y))) (blocks i hi (q,x)) at he
  simpa only [matrix,ite_true] using he

theorem liftOp_sub (a b : Op G) :
    liftOp i hi (a-b) = liftOp i hi a - liftOp i hi b :=
  map_sub (liftHom i hi) a b

theorem liftOp_trunc (a : Op G) (F : Finset G) :
    liftOp i hi (trunc a F) = ∑ g ∈ F, vec a g • lhs (i g) := by
  change liftHom i hi (trunc a F) = _
  rw [trunc,map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_smul]
  exact congrArg (fun x => vec a g • x) (liftOp_lhs i hi g)

/-- Restriction to the distinguished coset. -/
private def restrictFirst (hi : Function.Injective i) : V H →L[ℂ] V G := by
  let L : V H →ₗ[ℂ] V G := {
    toFun := fun v => slice i hi v (coset i 1)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  refine L.mkContinuous 1 (fun v => ?_)
  rw [one_mul]
  have h := slices i hi v
  exact le_of_sq_le_sq ((h.summable.le_tsum (coset i 1)
    (fun _ _ => sq_nonneg _)).trans_eq h.tsum_eq) (norm_nonneg _)

private theorem restrictFirst_apply (v : V H) (x : G) :
    restrictFirst i hi v x = v (i x) := by
  change v (blocks i hi (coset i 1,x)) = _
  rw [first_block]

private theorem restrictFirst_adjoint (x : G) :
    (restrictFirst i hi).adjoint (e x) = e (i x) := by
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left,inner_e,inner_e,restrictFirst_apply]

/-- Every operator of the subgroup algebra comes from the regular representation
of the subgroup. Its compression has the same first column on the subgroup,
and the two columns both vanish off the subgroup. -/
theorem liftHom_onto (b : Op H) (hb : b ∈ groupVN i.range) :
    ∃ a : Op G, a ∈ groupVN (⊤ : Subgroup G) ∧ liftHom i hi a = b := by
  let p := restrictFirst i hi
  let a := p.comp (b.comp p.adjoint)
  have he (x y : G) : a (e x) y = b (e (i x)) (i y) := by
    change restrictFirst i hi (b ((restrictFirst i hi).adjoint (e x))) y = _
    rw [restrictFirst_adjoint,restrictFirst_apply]
  have hv (y : G) : vec a y = vec b (i y) := by
    rw [vec,he,map_one]
    rfl
  have hb' := standard_groupVN _ _ hb
  have ha : InLG a := by
    intro x y
    rw [he,hb',hv,map_mul,map_inv]
  refine ⟨a,(mem_groupVN_iff _).mpr ⟨ha,fun _ _ => Subgroup.mem_top _⟩,?_⟩
  change liftOp i hi a = b
  have hc : vec (liftOp i hi a) = vec b := by
    apply lp.ext
    funext y
    by_cases h : y ∈ i.range
    · obtain ⟨x,rfl⟩ := h
      rw [liftOp_vec,hv]
    · exact (not_ne_iff.mp (mt (liftOp_support i hi a y) h)).trans
        (not_ne_iff.mp (mt (support_groupVN _ hb y) h)).symm
  apply op_ext
  intro x
  apply lp.ext
  funext y
  rw [liftOp_inLG i hi ha,hb',hc]

end GroupBetti.MW.VN
