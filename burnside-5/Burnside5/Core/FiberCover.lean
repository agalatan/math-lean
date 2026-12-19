-- Burnside5/Core/FiberCover.lean
import Burnside5.Core.Avoidance

namespace Burnside5

namespace Burnside.Fibers
open Subgroup Residual LF
variable {G : Type} [Group G] {x y u v : G} {I : Type} [Fintype I]

theorem differences_image [(K G).FiniteIndex] {Q : Type} [Group Q]
    (f : G →* Q) (sur : Function.Surjective f) (hu : differences u (K G) = K G) :
    differences (f u) (K Q) = K Q := by
  have := FiniteIndex.map_of_surjective (K G) sur
  refine le_antisymm (Axis.differences_le _) ((K_le ((K G).map f)).trans ?_)
  apply map_le_iff_le_comap.mpr
  conv_lhs => rw [← hu]
  apply (closure_le _).mpr
  rintro _ ⟨k,hk,rfl⟩
  change f (cm u k) ∈ differences (f u) (K Q)
  exact subset_closure ⟨f k,K_le_comap f hk,by simp only [cm,cj,map_inv,map_mul]⟩

/-- No finite union of cosets of infinite-index subnormal subgroups
can contain these commutator values. -/
theorem avoid_cosets [Group.FG G] [(K G).FiniteIndex] (h : Five G)
    (hu : differences u (K G) = K G) (hv : differences v (K G) = K G)
    (a : G) (H : I → Subgroup G) (sub : ∀ i, (H i).IsSubnormal)
    (hi : ∀ i, ¬ (H i).FiniteIndex) (T : Set G) (ht : T.Finite) :
    ∃ k ∈ K G, ∀ i, ∀ t ∈ T, t⁻¹ * cm u (cj v (k*a)) ∉ H i := by
  apply avoid h (fun k => cm u (cj v (k*a))) _ _ H sub hi T ht
  · intro D _ _ k l e
    simp only [cm,cj,map_inv,map_mul,e]
  · intro D _ kd
    let f := QuotientGroup.mk' D
    have sur : Function.Surjective f := QuotientGroup.mk'_surjective D
    have : Group.FG (G ⧸ D) := Group.fg_of_surjective sur
    have := FiniteIndex.map_of_surjective (K G) sur
    have : (K (G ⧸ D)).FiniteIndex :=
      finiteIndex_of_le (H := (K G).map f) (map_le_iff_le_comap.mpr (K_le_comap f))
    change ¬ (f '' values u v a).Finite
    rw [values_image f sur, ← one_fiber (five_of_surjective h f sur)
      (differences_image f sur hu) (differences_image f sur hv)]
    exact fun fin => kd.2.1 (finiteIndex_iff_finite_quotient.mpr fin)

theorem cover [Group.FG G] [(K G).FiniteIndex] (h : Five G)
    (hu : differences u (K G) = K G) (hv : differences v (K G) = K G)
    (a : G) (H : I → Subgroup G) (sub : ∀ i, (H i).IsSubnormal)
    (t : I → G) (cov : ∀ k ∈ K G, ∃ i, (t i)⁻¹ * cm u (cj v (k*a)) ∈ H i) :
    ∃ i, (H i).FiniteIndex := by
  by_contra! hi
  obtain ⟨k,hk,out⟩ := avoid_cosets h hu hv a H sub hi _ (Set.finite_range t)
  obtain ⟨i,e⟩ := cov k hk
  exact out i (t i) (Set.mem_range_self i) e

/-- Take the same generator in both positions and restrict the
conjugator to the thirteenth lower central subgroup. -/
theorem self_cover (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (H : I → Subgroup G) (sub : ∀ i, (H i).IsSubnormal) (t : I → G)
    (cov : ∀ k ∈ (⊤ : Subgroup G).lowerCentralSeries 12,
      ∃ i, (t i)⁻¹ * cm x (cj x k) ∈ H i) :
    ∃ i, (H i).FiniteIndex := by
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have := (PC.residual_bound_of_step PC.step h gen).1
  apply cover h (generator h gen) (generator h gen) 1 H sub t
  simpa only [mul_one,residual_gamma h gen] using cov

end Burnside.Fibers

end Burnside5
