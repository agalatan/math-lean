-- group-betti/GroupBetti/DimTrace.lean
import GroupBetti.DimBase
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Cyclicity of the two-column trace
Inversion exchanges the summands in the two matrix products.
The argument applies without countability assumptions.
-/
noncomputable section
namespace GroupBetti.MW.BP
open scoped lp RealInnerProductSpace Classical
variable {G : Type*} [Group G] {T S : Op G}

private def deltaPair (G : Type*) [Group G] (i : Bool) : E G :=
  if i then d₂ G else d₁ G

private def coord (i : Bool) (v : E G) : H G :=
  if i then v.ofLp.2 else v.ofLp.1

private theorem shift_delta (x : G) : shift x⁻¹ (δ G) = lp.single 2 x 1 := by
  apply lp.ext
  funext y
  change (lp.single 2 (1:G) (1:ℝ) : H G) (y*x⁻¹) =
    (lp.single 2 x 1 : H G) y
  simp [lp.single_apply,Pi.single_apply,mul_inv_eq_one]

private theorem shift_z (x : G) : shift x (0 : H G) = 0 := by
  apply lp.ext
  rfl

private theorem inner_d (v : E G) (i : Bool) :
    ⟪v,deltaPair G i⟫ = coord i v 1 := by
  cases i <;> simp [deltaPair,d₁,d₂,coord,δ,lp.inner_single_right]

private theorem inner_shift_d (v : E G) (i : Bool) (x : G) :
    ⟪v,R x⁻¹ (deltaPair G i)⟫ = coord i v x := by
  cases i <;>
    simp [deltaPair,d₁,d₂,R,coord,shift_z,shift_delta,lp.inner_single_right]

private theorem adj_coord (ht : Eqv T) (i j : Bool) (x : G) :
    coord j (ContinuousLinearMap.adjoint T (deltaPair G i)) x =
      coord i (T (deltaPair G j)) x⁻¹ := by
  rw [← inner_shift_d,ContinuousLinearMap.adjoint_inner_left,ht,
    real_inner_comm,inner_d]
  cases i <;> simp [R,coord,shift]


private def cross (T S : Op G) (i j : Bool) : ℝ :=
  ⟪coord j (S (deltaPair G i)),coord j (ContinuousLinearMap.adjoint T (deltaPair G i))⟫

private theorem flip_cross (ht : Eqv T) (hs : Eqv S) (i j : Bool) :
    cross T S i j = cross S T j i := by
  unfold cross
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine Eq.trans (tsum_congr ?_) ((Equiv.inv G).tsum_eq _)
  intro x
  simp only [Equiv.inv_apply,adj_coord ht,adj_coord hs,inv_inv]
  exact real_inner_comm _ _

private theorem split_trace (T S : Op G) :
    tr (T.comp S) = (cross T S false false + cross T S false true) +
      (cross T S true false + cross T S true true) := by
  simp only [tr,ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.adjoint_inner_right T,← ContinuousLinearMap.adjoint_inner_right T]
  rfl

theorem cyclic (ht : Eqv T) (hs : Eqv S) : tr (T.comp S) = tr (S.comp T) := by
  rw [split_trace,split_trace S T]
  simp only [flip_cross ht hs]
  abel

end GroupBetti.MW.BP
