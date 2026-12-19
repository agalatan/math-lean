-- group-betti/GroupBetti/DimLattice.lean
import GroupBetti.DimShift

/-! # Dimension inequalities for the lattice of two-column invariant spaces

A dimension bound on a sum follows by taking orthogonal complements.
For intersections we project from the first space onto the orthogonal
complement of the second, and compute the kernel projection explicitly. -/
noncomputable section
namespace GroupBetti.MW.BP
open scoped lp RealInnerProductSpace Classical
variable {G : Type*} {U V : Sub G}

private theorem closed_eq (hc : IsClosed (U : Set (E G))) : U.topologicalClosure = U :=
  SetLike.coe_injective hc.closure_eq

private theorem πmem (hc : IsClosed (U : Set (E G))) (x : E G) : π U x ∈ U := by
  have hm : π U x ∈ U.topologicalClosure := by
    unfold π
    exact Submodule.starProjection_apply_mem _ _
  rwa [closed_eq hc] at hm

private theorem πself {x : E G} (h : x ∈ U) : π U x = x := by
  unfold π
  exact Submodule.starProjection_eq_self_iff.mpr (U.le_topologicalClosure h)

private theorem πinner (x : E G) {y : E G} (hy : y ∈ U) :
    ⟪x - π U x,y⟫ = 0 := by
  unfold π
  exact Submodule.starProjection_inner_eq_zero x y (U.le_topologicalClosure hy)

private theorem πeq (hc : IsClosed (U : Set (E G))) {x y : E G} (hy : y ∈ U)
    (hh : ∀ z ∈ U, ⟪x - y,z⟫ = 0) : π U x = y := by
  unfold π
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (U.le_topologicalClosure hy) ?_
  rwa [closed_eq hc]

private theorem πdiag (U : Sub G) (x : E G) : ⟪π U x,x⟫ = ‖π U x‖^2 := by
  have : IsClosed (U.topologicalClosure : Set (E G)) := U.isClosed_topologicalClosure
  let : CompleteSpace U.topologicalClosure := IsClosed.completeSpace_coe
  have h := (U.topologicalClosure.mem_orthogonal _).mp
    (U.topologicalClosure.sub_starProjection_mem_orthogonal x) _
    (U.topologicalClosure.starProjection_apply_mem x)
  rw [inner_sub_right,real_inner_self_eq_norm_sq] at h
  exact sub_eq_zero.mp h

private theorem πnorm (h : U ≤ V) (x : E G) : ‖π U x‖ ≤ ‖π V x‖ := by
  have : IsClosed (U.topologicalClosure : Set (E G)) := U.isClosed_topologicalClosure
  let : CompleteSpace U.topologicalClosure := IsClosed.completeSpace_coe
  have : IsClosed (V.topologicalClosure : Set (E G)) := V.isClosed_topologicalClosure
  let : CompleteSpace V.topologicalClosure := IsClosed.completeSpace_coe
  have hcomp : (π U).comp (π V) = π U :=
    Submodule.starProjection_comp_starProjection_of_le (Submodule.topologicalClosure_mono h)
  have he : π U (π V x) = π U x := DFunLike.congr_fun hcomp x
  rw [← he]
  exact U.topologicalClosure.norm_starProjection_apply_le _

variable [Group G]
theorem dim_mono : Monotone (dim (G:=G)) := by
  intro U V h
  unfold dim tr
  simp only [πdiag]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (πnorm h _) _)
    (pow_le_pow_left₀ (norm_nonneg _) (πnorm h _) _)

omit [Group G] in
private theorem πorth (U : Sub G) (x : E G) : π Uᗮ x = x - π U x := by
  refine πeq U.isClosed_orthogonal ((U.mem_orthogonal' _).mpr (fun y hy => πinner x hy)) ?_
  intro z hz
  have hm : π U x ∈ U.topologicalClosure := by
    unfold π
    exact Submodule.starProjection_apply_mem _ _
  rw [← Submodule.orthogonal_orthogonal_eq_closure] at hm
  rw [sub_sub_cancel]
  exact (Uᗮ.mem_orthogonal' _).mp hm z hz

private theorem d₁_norm : ⟪d₁ G,d₁ G⟫ = 1 := by
  simp [d₁,δ]

private theorem d₂_norm : ⟪d₂ G,d₂ G⟫ = 1 := by
  simp [d₂,δ]

theorem dim_orthogonal (U : Sub G) : dim Uᗮ = 2 - dim U := by
  unfold dim tr
  rw [πorth,πorth,inner_sub_left,inner_sub_left,d₁_norm,d₂_norm]
  ring

private def residual (U V : Sub G) : Op G := (π Vᗮ).comp (π U)

omit [Group G] in
private theorem res_ker (hcv : IsClosed (V : Set (E G))) (x : E G) :
    x ∈ (residual U V).ker ↔ π U x ∈ V := by
  change π Vᗮ (π U x) = 0 ↔ π U x ∈ V
  rw [πorth,sub_eq_zero]
  exact ⟨fun h => h.symm ▸ πmem hcv (π U x),fun h => (πself h).symm⟩


omit [Group G] in
private theorem res_proj (hcu : IsClosed (U : Set (E G)))
    (hcv : IsClosed (V : Set (E G))) (x : E G) :
    π (residual U V).ker x = x - π U x + π (U ⊓ V) x := by
  have hc : IsClosed ((U ⊓ V : Sub G) : Set (E G)) := hcu.inter hcv
  have hmid : π (U ⊓ V) x ∈ U ⊓ V := πmem hc x
  have hpi : π U (π (U ⊓ V) x) = π (U ⊓ V) x := πself hmid.1
  apply πeq (residual U V).isClosed_ker
  · rw [res_ker hcv,map_add,map_sub,πself (πmem hcu x),sub_self,zero_add,hpi]
    exact hmid.2
  · intro y hy
    have hpy : π U y ∈ U ⊓ V := ⟨πmem hcu y,(res_ker hcv y).mp hy⟩
    rw [show x - (x - π U x + π (U ⊓ V) x) = π U x - π (U ⊓ V) x by abel]
    have h1 := πinner (U:=U ⊓ V) x hpy
    have h2 := πinner (U:=U) x hpy.1
    have h3 := πinner (U:=U) y (U.sub_mem (πmem hcu x) hmid.1)
    rw [real_inner_comm,inner_sub_right] at h3
    rw [inner_sub_left] at h1 h2 h3 ⊢
    rw [inner_sub_left] at h3
    linarith

theorem dim_meet (rank : ∀ T : Op G, Eqv T → dim T.ker + dim T.range = 2)
    (U V : Sub G) (hu : Inv U) (hv : Inv V) (hcu : IsClosed (U : Set (E G)))
    (hcv : IsClosed (V : Set (E G))) : dim U + dim V ≤ 2 + dim (U ⊓ V) := by
  have he : Eqv (residual U V) := by
    intro x v
    change π Vᗮ (π U (R x v)) = R x (π Vᗮ (π U v))
    rw [hu.project x v,hv.orthogonal.project x]
  have hr : (residual U V).range ≤ Vᗮ := by
    rintro _ ⟨x,rfl⟩
    exact πmem V.isClosed_orthogonal (π U x)
  have hk : dim (residual U V).ker = 2 - dim U + dim (U ⊓ V) := by
    unfold dim tr
    simp only [res_proj hcu hcv,inner_add_left,inner_sub_left,d₁_norm,d₂_norm]
    ring
  have hm := dim_mono hr
  rw [dim_orthogonal] at hm
  linarith only [rank _ he,hk,hm]

theorem dim_join (rank : ∀ T : Op G, Eqv T → dim T.ker + dim T.range = 2)
    (U V : Sub G) (hu : Inv U) (hv : Inv V) : dim (U ⊔ V) ≤ dim U + dim V := by
  have he : Uᗮ ⊓ Vᗮ = (U ⊔ V)ᗮ := by
    refine le_antisymm ?_ (le_inf (Submodule.orthogonal_le le_sup_left)
      (Submodule.orthogonal_le le_sup_right))
    intro x hx
    apply (Submodule.mem_orthogonal _ _).mpr
    intro w hw
    obtain ⟨u,hu',v,hv',rfl⟩ := Submodule.mem_sup.mp hw
    rw [inner_add_left,(U.mem_orthogonal x).mp hx.1 u hu',
      (V.mem_orthogonal x).mp hx.2 v hv',add_zero]
  have h := dim_meet rank Uᗮ Vᗮ hu.orthogonal hv.orthogonal
    U.isClosed_orthogonal V.isClosed_orthogonal
  rw [he,dim_orthogonal,dim_orthogonal,dim_orthogonal] at h
  linarith

end GroupBetti.MW.BP
