-- group-betti/GroupBetti/DimGraphLimit.lean
import GroupBetti.DimGraph
import GroupBetti.DimShift

/-! # Equivariance and the range projection from graph projections -/
namespace GroupBetti.MW.BP
open Filter
open scoped RealInnerProductSpace Topology

variable {G : Type*}

private theorem unique_S (T : Op G) (n : ℕ) (v w : E G)
    (hw : ∀ x : E G, ⟪w,x⟫ + ⟪(n:ℝ) • T w,(n:ℝ) • T x⟫ = ⟪v,(n:ℝ) • T x⟫) :
    S T n v = w := by
  have he (z : E G) : ⟪S T n v - w,z⟫ + ⟪(n:ℝ) • T (S T n v - w),(n:ℝ) • T z⟫ = 0 := by
    rw [map_sub,smul_sub,inner_sub_left,inner_sub_left]
    linarith only [S_identity T n v z,hw z]
  have h := he (S T n v - w)
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [sq_nonneg ‖(n:ℝ) • T (S T n v - w)‖]

theorem S_eqv [Group G] {T : Op G} (h : Eqv T) (n : ℕ) : Eqv (S T n) := by
  intro g v
  apply unique_S
  intro x
  obtain ⟨y,rfl⟩ := (Riso g).surjective x
  have hh (u : E G) : T (Riso g u) = Riso g (T u) := h _ _
  rw [← Riso_apply,← Riso_apply,hh,hh,← map_smul (Riso g),← map_smul (Riso g),
    LinearIsometryEquiv.inner_map_map,LinearIsometryEquiv.inner_map_map,
    LinearIsometryEquiv.inner_map_map]
  exact S_identity T n v y

private theorem graph_test (T : Op G) (v x : E G) (n : ℕ) (hn : 0 < n) :
    2 * ⟪v,T x⟫ - ‖T x‖^2 - ‖(n:ℝ)⁻¹ • x‖^2 ≤
      ⟪(n:ℝ) • T (S T n v),v⟫ := by
  have ht : (n:ℝ) • T ((n:ℝ)⁻¹ • x) = T x := by
    rw [map_smul,smul_inv_smul₀ (by positivity : (n:ℝ) ≠ 0)]
  have he := S_identity T n v ((n:ℝ)⁻¹ • x)
  rw [ht] at he
  have h1 := sq_nonneg ‖S T n v - (n:ℝ)⁻¹ • x‖
  have h2 := sq_nonneg ‖(n:ℝ) • T (S T n v) - T x‖
  rw [norm_sub_sq_real] at h1 h2
  linarith only [h1,h2,he,S_energy T n v]

theorem graph_limit (T : Op G) (v : E G) :
    Tendsto (fun n : ℕ => ⟪(n:ℝ) • T (S T n v),v⟫) atTop (𝓝 ⟪π T.range v,v⟫) := by
  let p := π T.range v
  have hp : p ∈ T.range.topologicalClosure := by
    unfold p π
    exact Submodule.starProjection_apply_mem _ _
  have ho (y) (hy : y ∈ T.range.topologicalClosure) : ⟪v - p,y⟫ = 0 := by
    unfold p π
    exact Submodule.starProjection_inner_eq_zero v y hy
  have hpv := ho p hp
  rw [inner_sub_left,real_inner_self_eq_norm_sq,real_inner_comm] at hpv
  change Tendsto _ _ (𝓝 ⟪p,v⟫)
  apply tendsto_order.mpr
  constructor
  · intro r hr
    obtain ⟨x,hx⟩ : ∃ x : E G, r < 2 * ⟪v,T x⟫ - ‖T x‖^2 := by
      by_contra! h
      have hh : closure (T.range : Set (E G)) ⊆ {y | 2 * ⟪v,y⟫ - ‖y‖^2 ≤ r} :=
        closure_minimal (by rintro _ ⟨u,rfl⟩; exact h u) (isClosed_le (by fun_prop) continuous_const)
      have ht : 2 * ⟪v,p⟫ - ‖p‖^2 ≤ r := hh hp
      rw [real_inner_comm] at ht
      linarith only [ht,hpv,hr]
    have ht : Tendsto (fun n : ℕ => ‖(n:ℝ)⁻¹ • x‖^2) atTop (𝓝 0) := by
      simpa using ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.smul
        (tendsto_const_nhds (x := x))).norm.pow 2
    filter_upwards [ht.eventually_lt_const (sub_pos.mpr hx),eventually_gt_atTop 0] with n hh hn
    exact lt_of_lt_of_le (by linarith only [hh]) (graph_test T v x n hn)
  · intro r hr
    refine Eventually.of_forall fun n => lt_of_le_of_lt ?_ hr
    let y := (n:ℝ) • T (S T n v)
    have hy : y ∈ T.range.topologicalClosure :=
      T.range.le_topologicalClosure (T.range.smul_mem _ ⟨_,rfl⟩)
    have hh := ho y hy
    rw [inner_sub_left,real_inner_comm] at hh
    have hu := sq_nonneg ‖p - y‖
    rw [norm_sub_sq_real] at hu
    have he : ‖S T n v‖^2 + ‖y‖^2 = ⟪y,v⟫ := S_energy T n v
    change ⟪y,v⟫ ≤ ⟪p,v⟫
    linarith only [hpv,hh,hu,he,sq_nonneg ‖S T n v‖]

end GroupBetti.MW.BP
