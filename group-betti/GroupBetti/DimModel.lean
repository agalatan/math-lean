-- group-betti/GroupBetti/DimModel.lean
import GroupBetti.DimShift
import GroupBetti.BP

/-! # The trace model on generator pairs -/
noncomputable section
namespace GroupBetti.MW.BP
open Burnside
open scoped lp RealInnerProductSpace Classical
variable {G : Type*}

def unpack (G : Type*) : E G ≃L[ℝ] Pair G :=
  WithLp.prodContinuousLinearEquiv 2 ℝ (H G) (H G)

def liftPair (U : Space G) : Sub G :=
  U.comap (unpack G).toLinearEquiv.toLinearMap

theorem lift_closed {U : Space G} (h : IsClosed (U : Set (Pair G))) :
    IsClosed (liftPair U : Set (E G)) := h.preimage (unpack G).continuous

theorem lift_sup (U V : Space G) : liftPair (U ⊔ V) = liftPair U ⊔ liftPair V := by
  refine le_antisymm ?_ (sup_le (Submodule.comap_mono le_sup_left)
    (Submodule.comap_mono le_sup_right))
  intro x hx
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp (show x.ofLp ∈ U ⊔ V from hx)
  refine Submodule.mem_sup.mpr ⟨WithLp.toLp 2 u,hu,WithLp.toLp 2 v,hv,?_⟩
  exact (unpack G).injective he

theorem lift_inf (U V : Space G) : liftPair (U ⊓ V) = liftPair U ⊓ liftPair V := rfl

theorem pi_closed {U : Sub G} (hc : IsClosed (U : Set (E G))) {x y : E G}
    (hy : y ∈ U) (hp : ∀ z ∈ U, ⟪y,z⟫ = ⟪x,z⟫) :
    π U x = y := by
  unfold π
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (U.le_topologicalClosure hy)
  intro w hw
  rw [inner_sub_left,hp _ (U.topologicalClosure_minimal le_rfl hc hw),sub_self]


variable [Group G]

theorem lift_trace (U : Space G) (hc : IsClosed (U : Set (Pair G)))
    (u : Pair G) (hu : u ∈ U) (v : Pair G) (hv : v ∈ U)
    (h1 : ∀ w ∈ U, ⟪u.1,w.1⟫ + ⟪u.2,w.2⟫ = w.1 1)
    (h2 : ∀ w ∈ U, ⟪v.1,w.1⟫ + ⟪v.2,w.2⟫ = w.2 1) :
    dim (liftPair U) = u.1 1 + v.2 1 := by
  have he : π (liftPair U) (d₁ G) = WithLp.toLp 2 u := by
    refine pi_closed (lift_closed hc) hu ?_
    intro z hz
    simpa [d₁,δ,lp.inner_single_left] using h1 z.ofLp hz
  have hf : π (liftPair U) (d₂ G) = WithLp.toLp 2 v := by
    refine pi_closed (lift_closed hc) hv ?_
    intro z hz
    simpa [d₂,δ,lp.inner_single_left] using h2 z.ofLp hz
  unfold dim tr
  rw [he,hf]
  simp [d₁,d₂,δ,lp.inner_single_right]

def vertical (G : Type*) : Space G :=
  LinearMap.ker (LinearMap.fst ℝ (H G) (H G))

theorem dim_vertical : dim (liftPair (vertical G)) = 1 := by
  have hc : IsClosed (vertical G : Set (Pair G)) := isClosed_eq continuous_fst continuous_const
  rw [lift_trace _ hc 0 (zero_mem _) (0,δ G) rfl]
  · simp [δ]
  · intro w hw
    simp [show w.1 = 0 from hw]
  · intro w _
    simp [δ, lp.inner_single_left]


theorem lift_inv {U : Space G} (h : Stable U) : Inv (liftPair U) :=
  fun x v hv => h (shiftCLM x) (shift_regular x) v.ofLp hv

theorem image_bound (hr : ∀ T : Op G, Eqv T → dim T.ker + dim T.range = 2)
    (hm : Monotone (dim (G:=G))) (T : H G →ₗ[ℝ] Pair G) (ht : Continuous T)
    (he : ∀ L : H G →L[ℝ] H G, (∀ g v, L (regular G g v) = regular G g (L v)) →
      ∀ x, T (L x) = (L (T x).1,L (T x).2)) :
    dim (liftPair T.range) ≤ 1 := by
  let L : H G →L[ℝ] Pair G := ⟨T,ht⟩
  let A : Op G := (unpack G).symm.toContinuousLinearMap.comp
    (L.comp (WithLp.fstL 2 ℝ (H G) (H G)))
  have heq : Eqv A := fun x v =>
    (unpack G).injective (he (shiftCLM x) (shift_regular x) v.ofLp.1)
  have hk : liftPair (vertical G) ≤ A.ker := by
    intro x hx
    change x.ofLp.1 = 0 at hx
    change (unpack G).symm (L x.ofLp.1) = 0
    rw [hx,map_zero,map_zero]

  have hi : liftPair T.range ≤ A.range := by
    intro x hx
    obtain ⟨y,hy⟩ := (show x.ofLp ∈ T.range from hx)
    exact ⟨WithLp.toLp 2 (y,0),(unpack G).injective hy⟩
  have hh := hm hk
  rw [dim_vertical] at hh
  linarith only [hm hi,hh,hr A heq]

end GroupBetti.MW.BP
