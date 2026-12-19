-- Burnside5/Core/Coloring.lean
import Burnside5.Core.FiberCover

namespace Burnside5

namespace Burnside.Fibers
open Subgroup Residual LF
variable {G : Type} [Group G] {I : Type} [Fintype I] {u v : G}

/-- One color class supplies both endpoints of each difference. -/
def deltas (u v a : G) (color : G → I) (i : I) : Set (K G) :=
  {z | ∃ p ∈ values u v a, ∃ q ∈ values u v a, color p = i ∧ color q = i ∧ p⁻¹*q = z.val}

theorem difference_mem {a p q : G} (hp : p ∈ values u v a) (hq : q ∈ values u v a) :
    p⁻¹*q ∈ K G := by
  obtain ⟨j,hj,rfl⟩ := hp
  obtain ⟨k,hk,rfl⟩ := hq
  have r := (K G).mul_mem
    ((K G).inv_mem (shift_mem u v a ⟨j,hj,rfl⟩)) (shift_mem u v a ⟨k,hk,rfl⟩)
  simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] using r

/-- All the differences needed to generate the residual normally inside
itself can be chosen from one class of an arbitrary finite coloring. -/
theorem monochromatic [Group.FG G] [(K G).FiniteIndex] (h : Five G)
    (hu : differences u (K G) = K G) (hv : differences v (K G) = K G)
    (a : G) (color : G → I) :
    ∃ i, normalClosure (deltas u v a color i) = ⊤ := by
  classical
  have pick (i : I) : ∃ t : G, ∀ z ∈ values u v a, color z = i →
      t ∈ values u v a ∧ color t = i := by
    by_cases hz : ∃ z ∈ values u v a, color z = i
    · obtain ⟨z,hz,e⟩ := hz
      exact ⟨z,fun _ _ _ => ⟨hz,e⟩⟩
    exact ⟨1,fun z he e => (hz ⟨z,he,e⟩).elim⟩
  choose t ht using pick
  let H := fun i => normalClosure ((K G).subtype '' deltas u v a color i)
  have hc : ∀ k ∈ K G, ∃ i, (t i)⁻¹ * cm u (cj v (k*a)) ∈ H i := by
    intro k hk
    let z := cm u (cj v (k*a))
    let i := color z
    have hz : z ∈ values u v a := ⟨k,hk,rfl⟩
    obtain ⟨hp,he⟩ := ht i z hz rfl
    refine ⟨i,subset_normalClosure ?_⟩
    exact ⟨⟨_,difference_mem hp hz⟩,⟨t i,hp,z,hz,he,rfl,rfl⟩,rfl⟩
  obtain ⟨i,fi⟩ := cover h hu hv a H (fun i => (show (H i).Normal from
    normalClosure_normal).isSubnormal) t hc
  exact ⟨i,(JI.ambient_iff_internal h _).mp (finiteIndex_iff_finite_quotient.mp fi)⟩

end Burnside.Fibers

end Burnside5
