-- group-betti/GroupBetti/DimGraph.lean
import GroupBetti.DimBase

/-! # A regularized inverse via graph projection -/
namespace GroupBetti.MW.BP
open scoped RealInnerProductSpace
noncomputable section

variable {G : Type*}

private abbrev Double (G : Type*) := WithLp 2 (E G × E G)

private def left : Double G →L[ℝ] E G :=
  (ContinuousLinearMap.fst ℝ (E G) (E G)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (E G) (E G)).toContinuousLinearMap

private def right : Double G →L[ℝ] E G :=
  (ContinuousLinearMap.snd ℝ (E G) (E G)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (E G) (E G)).toContinuousLinearMap

private def inc : E G →L[ℝ] Double G :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (E G) (E G)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (E G) (E G))

private def defect (T : Op G) (n : ℕ) : Double G →L[ℝ] E G :=
  right - (n:ℝ) • (T.comp left)

private abbrev graph (T : Op G) (n : ℕ) := (defect T n).ker

private theorem graph_iff (T : Op G) (n : ℕ) (x : Double G) :
    x ∈ graph T n ↔ x.ofLp.2 = (n:ℝ) • T x.ofLp.1 := by
  change x.ofLp.2 - (n:ℝ) • T x.ofLp.1 = 0 ↔ _
  exact sub_eq_zero

private def proj (T : Op G) (n : ℕ) : Double G →L[ℝ] Double G := by
  have : IsClosed (graph T n : Set (Double G)) := (defect T n).isClosed_ker
  let : CompleteSpace (graph T n) := IsClosed.completeSpace_coe
  exact (graph T n).starProjection

def S (T : Op G) (n : ℕ) : Op G := left.comp ((proj T n).comp inc)

theorem S_identity (T : Op G) (n : ℕ) (v x : E G) :
    ⟪S T n v,x⟫ + ⟪(n:ℝ) • T (S T n v),(n:ℝ) • T x⟫ = ⟪v,(n:ℝ) • T x⟫ := by
  let U := graph T n
  have : IsClosed (U : Set (Double G)) := (defect T n).isClosed_ker
  let : CompleteSpace U := IsClosed.completeSpace_coe
  let p := U.starProjection (inc v)
  have hp : p ∈ U := (U.orthogonalProjectionOnto (inc v)).property
  have he : p.ofLp.2 = (n:ℝ) • T (S T n v) := (graph_iff T n p).mp hp
  let z := WithLp.toLp 2 (x,(n:ℝ) • T x)
  have hz : z ∈ U := (graph_iff T n z).mpr rfl
  have ho : ⟪inc v - p,z⟫ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal U _).mp
      (Submodule.sub_starProjection_mem_orthogonal (inc v)) z hz
  rw [inner_sub_left,WithLp.prod_inner_apply (inc v) z,WithLp.prod_inner_apply p z,he] at ho
  change ⟪(0:E G),x⟫ + ⟪v,(n:ℝ) • T x⟫ -
    (⟪S T n v,x⟫ + ⟪(n:ℝ) • T (S T n v),(n:ℝ) • T x⟫) = 0 at ho
  rw [inner_zero_left,zero_add] at ho
  exact (sub_eq_zero.mp ho).symm

theorem S_energy (T : Op G) (n : ℕ) (v : E G) :
    ‖S T n v‖^2 + ‖(n:ℝ) • T (S T n v)‖^2 = ⟪(n:ℝ) • T (S T n v),v⟫ := by
  rw [real_inner_comm,← S_identity,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]

theorem S_bound (T : Op G) (n : ℕ) (v : E G) : ‖S T n v‖ ≤ ‖v‖ := by
  have h := sq_nonneg ‖(n:ℝ) • T (S T n v) - v‖
  rw [norm_sub_sq_real] at h
  nlinarith [S_energy T n v, norm_nonneg v, sq_nonneg ‖(n:ℝ) • T (S T n v)‖]

end
end GroupBetti.MW.BP
