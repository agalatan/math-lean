-- group-betti/GroupBetti/DimShift.lean
import GroupBetti.DimBase

/-! # Right shifts and orthogonal projection on the standard module -/
noncomputable section
namespace GroupBetti.MW.BP
open Burnside
open scoped ENNReal lp RealInnerProductSpace
variable {G : Type*} [Group G]

theorem shift_apply (x : G) (v : H G) (y : G) : shift x v y = v (y*x) := rfl

def shiftIso (x : G) : H G ≃ₗᵢ[ℝ] H G where
  toFun := shift x
  invFun := shift x⁻¹
  left_inv v := by
    apply lp.ext
    funext y
    simp [shift_apply]
  right_inv v := by
    apply lp.ext
    funext y
    simp [shift_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' v := by
    have hp : 0 < (2:ℝ≥0∞).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow hp,lp.norm_eq_tsum_rpow hp]
    exact congrArg (fun z : ℝ => z ^ (1 / (2:ℝ≥0∞).toReal))
      ((Equiv.mulRight x).tsum_eq (fun y => ‖v y‖^(2:ℝ≥0∞).toReal))

def shiftCLM (x : G) : H G →L[ℝ] H G :=
  (shiftIso x).toLinearIsometry.toContinuousLinearMap

theorem shift_regular (x g : G) (v : H G) :
    shiftCLM x (regular G g v) = regular G g (shiftCLM x v) := by
  apply lp.ext
  funext y
  change shift x (regular G g v) y = regular G g (shift x v) y
  simp only [shift_apply,regular_apply,mul_assoc]

def Riso (x : G) : E G ≃ₗᵢ[ℝ] E G where
  toFun := R x
  invFun := R x⁻¹
  left_inv v := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext ((shiftIso x).symm_apply_apply v.ofLp.1)
      ((shiftIso x).symm_apply_apply v.ofLp.2)
  right_inv v := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext ((shiftIso x).apply_symm_apply v.ofLp.1)
      ((shiftIso x).apply_symm_apply v.ofLp.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    exact congrArg₂ (· + ·) (congrArg (· ^ 2) ((shiftIso x).norm_map v.ofLp.1))
      (congrArg (· ^ 2) ((shiftIso x).norm_map v.ofLp.2))

theorem Riso_apply (x : G) (v : E G) : Riso x v = R x v := rfl

theorem Riso_symm_apply (x : G) (v : E G) : (Riso x).symm v = R x⁻¹ v := rfl

theorem R_sub (x : G) (v w : E G) : R x (v-w) = R x v - R x w :=
  map_sub (Riso x) v w

theorem Inv.closure {U : Sub G} (h : Inv U) : Inv U.topologicalClosure := by
  intro x
  have hm : Set.MapsTo (Riso x) (U : Set (E G)) U := fun _ hv => h x hv
  exact hm.closure (Riso x).continuous

theorem Inv.orthogonal {U : Sub G} (h : Inv U) : Inv Uᗮ := by
  intro x v hv w hw
  change ⟪w,Riso x v⟫ = 0
  rw [real_inner_comm,LinearIsometryEquiv.inner_map_eq_flip,real_inner_comm]
  exact hv _ (h x⁻¹ hw)

theorem Inv.project {U : Sub G} (h : Inv U) : Eqv (π U) := by
  have : IsClosed (U.topologicalClosure : Set (E G)) := U.isClosed_topologicalClosure
  let : CompleteSpace U.topologicalClosure := IsClosed.completeSpace_coe
  intro x v
  let W := U.topologicalClosure
  change W.starProjection (Riso x v) = Riso x (W.starProjection v)
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact h.closure x (W.orthogonalProjectionOnto v).property
  intro w hw
  rw [← map_sub,LinearIsometryEquiv.inner_map_eq_flip]
  exact Submodule.starProjection_inner_eq_zero _ _ (h.closure x⁻¹ hw)

end GroupBetti.MW.BP
