-- group-betti/GroupBetti/DimKernel.lean
import GroupBetti.DimGraph
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # The kernel limit of the graph regularization
The first coordinates stay bounded and their images tend to zero.
Approximation by the adjoint range gives the limit on the orthogonal
complement of the kernel, even when the range is not closed.
-/
noncomputable section
namespace GroupBetti.MW.BP
open Filter
open scoped RealInnerProductSpace Topology
variable {G : Type*}

private theorem coordinate_bound {x y v : E G}
    (h : ⟪x,x⟫ + ⟪y,y⟫ = ⟪v,x⟫) :
    ‖x‖ ≤ ‖v‖ ∧ ‖y‖ ≤ ‖v‖ := by
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  have he := (le_abs_self _).trans (abs_real_inner_le_norm v x)
  have hx : ‖x‖ ≤ ‖v‖ := by nlinarith [sq_nonneg ‖y‖,norm_nonneg v]
  refine ⟨hx,?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hx (norm_nonneg v), sq_nonneg ‖x‖,norm_nonneg v]

private theorem range_limit (T : Op G) (v : E G) (x : ℕ → E G)
    (hx : ∀ n : ℕ, ‖x n‖ ≤ ‖v‖ ∧ ‖(n:ℝ) • T (x n)‖ ≤ ‖v‖)
    (w : E G) (hw : w ∈ T.kerᗮ) :
    Tendsto (fun n => ⟪x n,w⟫) atTop (𝓝 0) := by
  rw [T.orthogonal_ker, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hw
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨_,⟨u,rfl⟩,hu⟩ := Metric.mem_closure_iff.mp hw (ε/2/(‖v‖+1)) (by positivity)
  rw [dist_eq_norm,lt_div_iff₀ (by positivity)] at hu
  obtain ⟨N,hN⟩ := exists_nat_gt (‖v‖*‖u‖/(ε/2))
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (1:ℕ)] with n hn hn1
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn1
  have hnε := (div_lt_iff₀ (by positivity : 0 < ε/2)).mp (hN.trans_le (Nat.cast_le.mpr hn))
  have h₁ : |⟪x n,w-T.adjoint u⟫| < ε/2 := by
    refine (abs_real_inner_le_norm _ _).trans_lt
      ((mul_le_mul_of_nonneg_right (hx n).1 (norm_nonneg _)).trans_lt ?_)
    change ‖w-T.adjoint u‖ * (‖v‖+1) < ε/2 at hu
    linarith [norm_nonneg (w-T.adjoint u)]
  have h₂ : |⟪x n,T.adjoint u⟫| < ε/2 := by
    rw [ContinuousLinearMap.adjoint_inner_right]
    apply (abs_real_inner_le_norm _ _).trans_lt
    apply lt_of_mul_lt_mul_left _ hn'.le
    rw [← mul_assoc]
    have hnx := (hx n).2
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hn'] at hnx
    exact (mul_le_mul_of_nonneg_right hnx (norm_nonneg _)).trans_lt hnε
  rw [Real.dist_eq,sub_zero]
  rw [inner_sub_right] at h₁
  exact abs_lt.mpr ⟨by linarith [(abs_lt.mp h₁).1,(abs_lt.mp h₂).1],
    by linarith [(abs_lt.mp h₁).2,(abs_lt.mp h₂).2]⟩

theorem kernel_equation_limit (T : Op G) (v : E G) (x : ℕ → E G)
    (hx : ∀ (n : ℕ) (u : E G),
      ⟪x n,u⟫ + ⟪(n:ℝ) • T (x n),(n:ℝ) • T u⟫ = ⟪v,u⟫) :
    Tendsto (fun n => ⟪x n,v⟫) atTop (𝓝 ⟪π T.ker v,v⟫) := by
  let y := π T.ker v
  have hc : T.ker.topologicalClosure = T.ker :=
    SetLike.coe_injective (by rw [Submodule.topologicalClosure_coe,T.isClosed_ker.closure_eq])
  have hy : y ∈ T.ker := by
    have hc' : IsClosed (T.ker.topologicalClosure : Set (E G)) := T.ker.isClosed_topologicalClosure
    let : CompleteSpace T.ker.topologicalClosure := IsClosed.completeSpace_coe
    rw [← hc]
    exact T.ker.topologicalClosure.starProjection_apply_mem v
  have hw : v-y ∈ T.kerᗮ := by
    have hc' : IsClosed (T.ker.topologicalClosure : Set (E G)) := T.ker.isClosed_topologicalClosure
    let : CompleteSpace T.ker.topologicalClosure := IsClosed.completeSpace_coe
    rw [← hc]
    exact Submodule.sub_starProjection_mem_orthogonal v
  have hh (n : ℕ) : ⟪x n,y⟫ = ⟪y,v⟫ := by
    have hm : T y = 0 := hy
    simpa [hm,real_inner_comm v y] using hx n y
  have ht := range_limit T v x (fun n => coordinate_bound (hx n (x n))) _ hw
  have ht' := ht.add_const ⟪y,v⟫
  simp only [inner_sub_right,hh,sub_add_cancel,zero_add] at ht'
  exact ht'

theorem kernel_limit (T : Op G) (v : E G) :
    Tendsto (fun n : ℕ => ⟪v - (n:ℝ) • S T n (T v),v⟫) atTop (𝓝 ⟪π T.ker v,v⟫) := by
  refine kernel_equation_limit T v (fun n => v - (n:ℝ) • S T n (T v)) ?_
  intro n u
  have hh := S_identity T n (T v) u
  simp only [map_sub,map_smul,inner_sub_left,real_inner_smul_left] at hh ⊢
  linear_combination -(n:ℝ) * hh

end GroupBetti.MW.BP
