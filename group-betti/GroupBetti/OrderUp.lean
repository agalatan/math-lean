-- group-betti/GroupBetti/OrderUp.lean
import GroupBetti.OrderNorm

/-! # The conjugation norm before and after the FC quotient

Normalized pullback along G ∖ FC(G) → (G / FC(G)) ∖ {1} is a real
linear isometry intertwining every conjugation operator, including the
operators for the original walk and its return-deleted versions.
-/
noncomputable section
namespace GroupBetti.MW.Order
open FC Overlap Finset
open scoped ENNReal lp Classical RealInnerProductSpace
variable {G Ω : Type*} [Group G] [Fintype Ω] {μ : Law Ω} {X : Ω → G}

abbrev Outside (G : Type*) [Group G] := {x : G // x ∉ centre G}
abbrev SpaceUp (G : Type*) [Group G] := ℓ²(Outside G, ℝ)

def toNZ (x : Outside G) : NZ (Q G) :=
  ⟨proj G x.val,fun h => x.property ((QuotientGroup.eq_one_iff _).mp h)⟩

private def offEquiv : Outside G ≃ NZ (Q G) × centre G where
  toFun x := (toNZ x,⟨(rep G (toNZ x).val)⁻¹*x.val,
    QuotientGroup.eq.mp (show proj G (rep G (toNZ x).val) = proj G x.val from proj_rep _)⟩)
  invFun y := ⟨rep G y.1.val*y.2.val,by
    intro hm
    have h : proj G (rep G y.1.val*y.2.val) = 1 := (QuotientGroup.eq_one_iff _).mpr hm
    have he : proj G y.2.val = 1 := (QuotientGroup.eq_one_iff _).mpr y.2.property
    rw [map_mul,proj_rep,he,mul_one] at h
    exact y.1.property h⟩
  left_inv x := Subtype.ext (by simp)
  right_inv y := by
    have he : proj G y.2.val = 1 := (QuotientGroup.eq_one_iff _).mpr y.2.property
    exact Prod.ext (Subtype.ext (by simp [toNZ,proj_rep,he]))
      (Subtype.ext (by simp [toNZ,proj_rep,he]))

def backUp (s : G) (x : Outside G) : Outside G :=
  ⟨s⁻¹*x.val*s,fun h => by
    have he : proj G (s⁻¹*x.val*s) = 1 := (QuotientGroup.eq_one_iff _).mpr h
    rw [map_mul,map_mul,map_inv] at he
    exact (back (proj G s) (toNZ x)).property he⟩

def permUp (s : G) : Outside G ≃ Outside G where
  toFun := backUp s
  invFun := backUp s⁻¹
  left_inv x := Subtype.ext (by simp [backUp,mul_assoc])
  right_inv x := Subtype.ext (by simp [backUp,mul_assoc])

private theorem p2Up : 0 < (2:ℝ≥0∞).toReal := by norm_num

def shiftUp (s : G) (v : SpaceUp G) : SpaceUp G :=
  ⟨fun x => v (backUp s x), (memℓp_gen_iff p2Up).mpr
    ((permUp s).summable_iff.mpr ((lp.memℓp v).summable p2Up))⟩

def conjugateUp (s : G) : SpaceUp G ≃ₗᵢ[ℝ] SpaceUp G where
  toFun := shiftUp s
  invFun := shiftUp s⁻¹
  left_inv v := by
    apply lp.ext
    funext x
    exact congrArg (fun y => v y) ((permUp s).right_inv x)
  right_inv v := by
    apply lp.ext
    funext x
    exact congrArg (fun y => v y) ((permUp s).left_inv x)
  map_add' v w := by apply lp.ext; rfl
  map_smul' c v := by apply lp.ext; rfl
  norm_map' v := by
    rw [lp.norm_eq_tsum_rpow p2Up,lp.norm_eq_tsum_rpow p2Up v]
    congr 1
    exact (permUp s).tsum_eq (fun x => ‖v x‖ ^ (2:ℝ≥0∞).toReal)

def operatorUp (μ : Law Ω) (X : Ω → G) : SpaceUp G →L[ℝ] SpaceUp G :=
  ∑ i, μ.w i • (conjugateUp (X i)).toContinuousLinearEquiv.toContinuousLinearMap

theorem operatorUp_apply (μ : Law Ω) (X : Ω → G) (v : SpaceUp G) :
    operatorUp μ X v = ∑ i, μ.w i • conjugateUp (X i) v := by
  simp [operatorUp]

theorem operatorUp_eval (μ : Law Ω) (X : Ω → G) (v : SpaceUp G) (x : Outside G) :
    operatorUp μ X v x = ∑ i, μ.w i * v (backUp (X i) x) := by
  rw [operatorUp_apply]
  simp only [lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  rfl


private def liftCoeff (v : Space (Q G)) (x : Outside G) :=
  v (toNZ x) / Real.sqrt (Nat.card (centre G))

private theorem sum_lift (hf : (centre G : Set G).Finite) (v : Space (Q G)) :
    HasSum (fun x => ‖liftCoeff v x‖^2) (‖v‖^2) := by
  let : Fintype (centre G) := hf.fintype
  let d := Nat.card (centre G)
  have hd : 0 < (d:ℝ) := by
    exact_mod_cast (show 0 < d from by rw [show d = _ from Nat.card_eq_fintype_card]; exact Fintype.card_pos)
  have hv : HasSum (fun x => ‖v x‖^2) (‖v‖^2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.hasSum_norm p2Up v
  let f (z : NZ (Q G) × centre G) := ‖v z.1‖^2 / (d:ℝ)
  have hh (x : NZ (Q G)) : HasSum (fun y : centre G => f (x,y)) (‖v x‖^2) := by
    have hc : (Fintype.card (centre G):ℝ) = d := by unfold d; rw [Nat.card_eq_fintype_card]
    simpa only [f,sum_const,card_univ,nsmul_eq_mul,hc,mul_div_cancel₀ _ hd.ne'] using
      hasSum_fintype (fun y : centre G => f (x,y))
  have hs : Summable f := by
    refine (summable_prod_of_nonneg (show 0 ≤ f from fun z => by unfold f; positivity)).mpr
      ⟨fun x => (hh x).summable,?_⟩
    simp_rw [fun x => (hh x).tsum_eq]
    exact hv.summable
  have he : HasSum f (‖v‖^2) := by
    rw [← (hs.hasSum.prod_fiberwise hh).unique hv]
    exact hs.hasSum
  refine ((offEquiv.hasSum_iff).mpr he).congr_fun ?_
  intro x
  symm
  change ‖v (toNZ x)‖^2 / (d:ℝ) = ‖v (toNZ x) / Real.sqrt (d:ℝ)‖^2
  simp only [norm_div,div_pow,Real.norm_eq_abs, sq_abs,Real.sq_sqrt hd.le]


private def pull (hf : (centre G : Set G).Finite) (v : Space (Q G)) : SpaceUp G :=
  ⟨liftCoeff v, (memℓp_gen_iff p2Up).mpr (by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact (sum_lift hf v).summable)⟩

def normalizedPullback (hf : (centre G : Set G).Finite) :
    Space (Q G) →ₗᵢ[ℝ] SpaceUp G where
  toFun := pull hf
  map_add' u v := by
    apply lp.ext
    funext x
    exact add_div _ _ _
  map_smul' c v := by
    apply lp.ext
    funext x
    exact mul_div_assoc _ _ _
  norm_map' v := by
    have h : HasSum (fun x => ‖pull hf v x‖^2) (‖pull hf v‖^2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.hasSum_norm p2Up (pull hf v)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h.unique (sum_lift hf v))

theorem intertwinesUp (μ : Law Ω) (X : Ω → G) (hf : (centre G : Set G).Finite)
    (v : Space (Q G)) :
    normalizedPullback hf (operator μ (proj G ∘ X) v) =
    operatorUp μ X (normalizedPullback hf v) := by
  apply lp.ext
  funext x
  have he (y : Space (Q G)) (z : Outside G) :
      normalizedPullback hf y z = y (toNZ z) / Real.sqrt (Nat.card (centre G)) := rfl
  rw [he,operatorUp_eval,operator_eval,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  have h : toNZ (backUp (X i) x) = back ((proj G ∘ X) i) (toNZ x) :=
    Subtype.ext (by simp [toNZ,backUp,back])
  rw [he,h,mul_div_assoc]

theorem norm_down_le_up (μ : Law Ω) (X : Ω → G) (hf : (centre G : Set G).Finite) :
    ‖operator μ (proj G ∘ X)‖ ≤ ‖operatorUp μ X‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
  intro v
  have h := (operatorUp μ X).le_opNorm (normalizedPullback hf v)
  rwa [← intertwinesUp,LinearIsometry.norm_map,LinearIsometry.norm_map] at h



/-! The reverse norm inequality follows from the triangle inequality
on each finite fibre. Nonnegative weights are essential in this step. -/
section
variable [Fintype (centre G)]

private def fibre (x : NZ (Q G)) : SpaceUp G →ₗ[ℝ] EuclideanSpace ℝ (centre G) where
  toFun v := WithLp.toLp 2 (fun z => v (offEquiv.symm (x,z)))
  map_add' v w := by ext; rfl
  map_smul' c w := by ext; rfl

private theorem fibre_energy (v : SpaceUp G) :
    HasSum (fun x => ‖fibre x v‖^2) (‖v‖^2) := by
  have h : HasSum (fun x => ‖v x‖^2) (‖v‖^2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.hasSum_norm p2Up v
  apply (offEquiv.symm.hasSum_iff.mpr h).prod_fiberwise
  intro x
  rw [EuclideanSpace.norm_sq_eq]
  exact hasSum_fintype _

private def profile (v : SpaceUp G) : Space (Q G) :=
  ⟨fun x => ‖fibre x v‖, (memℓp_gen_iff p2Up).mpr (by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_norm]
    exact (fibre_energy v).summable)⟩

private theorem profile_norm (v : SpaceUp G) : ‖profile v‖ = ‖v‖ := by
  have h : HasSum (fun x => ‖profile v x‖^2) (‖profile v‖^2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.hasSum_norm p2Up (profile v)
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  refine h.unique ?_
  simpa only [show ∀ x, profile v x = ‖fibre x v‖ from fun _ => rfl,norm_norm] using
    (show HasSum (fun x => ‖‖fibre x v‖‖^2) (‖v‖^2) from by simpa using fibre_energy v)


private theorem fibre_conjugate (s : G) (v : SpaceUp G) (x : NZ (Q G)) :
    ‖fibre x (conjugateUp s v)‖ = ‖fibre (back (proj G s) x) v‖ := by
  let k := fun z : centre G => offEquiv (backUp s (offEquiv.symm (x,z)))
  let d := back (proj G s) x
  have he (z : centre G) : k z = (d,(k z).2) := by
    refine Prod.ext ?_ rfl
    change toNZ (backUp s (offEquiv.symm (x,z))) = d
    have hh (y : Outside G) : toNZ (backUp s y) = back (proj G s) (toNZ y) :=
      Subtype.ext (by simp [toNZ,backUp,back])
    rw [hh]
    have he' : toNZ (offEquiv.symm (x,z)) = x :=
      congrArg Prod.fst (offEquiv.apply_symm_apply (x,z))
    rw [he']
  have hi : Function.Injective (fun z => (k z).2) := by
    intro z z' hz
    have h : k z = k z' := (he z).trans (by rw [show (k z).2 = (k z').2 from hz]; exact (he z').symm)
    exact congrArg Prod.snd
      (offEquiv.symm.injective ((permUp s).injective (offEquiv.injective h)))
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  refine Fintype.sum_bijective (fun z => (k z).2) ⟨hi,Finite.surjective_of_injective hi⟩ _ _ ?_
  intro z
  change ‖v (backUp s (offEquiv.symm (x,z)))‖^2 = ‖v (offEquiv.symm (d,(k z).2))‖^2
  rw [← he]
  simp only [k,Equiv.symm_apply_apply]


private theorem fibre_domination (μ : Law Ω) (X : Ω → G) (v : SpaceUp G) (x : NZ (Q G)) :
    ‖fibre x (operatorUp μ X v)‖ ≤ operator μ (proj G ∘ X) (profile v) x := by
  rw [operatorUp_apply,map_sum,operator_eval]
  refine (norm_sum_le _ _).trans_eq ?_
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (μ.pos i),fibre_conjugate]
  rfl

end

theorem norm_up_le_down (μ : Law Ω) (X : Ω → G) (hf : (centre G : Set G).Finite) :
    ‖operatorUp μ X‖ ≤ ‖operator μ (proj G ∘ X)‖ := by
  let : Fintype (centre G) := hf.fintype
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
  intro v
  have h := (operator μ (proj G ∘ X)).le_opNorm (profile v)
  rw [profile_norm] at h
  refine le_trans ?_ h
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  let w := operator μ (proj G ∘ X) (profile v)
  have hw : HasSum (fun x => ‖w x‖^2) (‖w‖^2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.hasSum_norm p2Up w
  refine hasSum_le (fun x => ?_) (fibre_energy (operatorUp μ X v)) hw
  exact pow_le_pow_left₀ (norm_nonneg _) ((fibre_domination μ X v x).trans
    (by rw [Real.norm_eq_abs]; exact le_abs_self _)) 2

/-- Under a finite FC kernel, pullback and fibre domination give equality
of operator norms for every probability law. Symmetry is unnecessary. -/
theorem norm_down_eq_up (μ : Law Ω) (X : Ω → G) (hf : (centre G : Set G).Finite) :
    ‖operator μ (proj G ∘ X)‖ = ‖operatorUp μ X‖ :=
  le_antisymm (norm_down_le_up μ X hf) (norm_up_le_down μ X hf)

end GroupBetti.MW.Order
