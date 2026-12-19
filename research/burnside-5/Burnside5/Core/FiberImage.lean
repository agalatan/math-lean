-- Burnside5/Core/FiberImage.lean
import Burnside5.Core.FiberFinite

namespace Burnside5

namespace Burnside.Fibers
open Subgroup Residual
variable {G : Type} [Group G] {x y : G}

/-- A surjection carries each residual fiber onto the corresponding fiber. -/
theorem values_image [(K G).FiniteIndex] {Q : Type} [Group Q]
    (f : G →* Q) (sur : Function.Surjective f) (x y a : G) :
    f '' values x y a = values (f x) (f y) (f a) := by
  have := FiniteIndex.map_of_surjective (K G) sur
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨k,hk,rfl⟩,rfl⟩
    exact ⟨f k,K_le_comap f hk,by simp only [cm,cj,map_inv,map_mul]⟩
  · rintro _ ⟨k,hk,rfl⟩
    obtain ⟨z,hz,rfl⟩ := mem_map.mp (K_le ((K G).map f) hk)
    exact ⟨_,⟨z,hz,rfl⟩,by simp only [cm,cj,map_inv,map_mul]⟩

/-- Each generator fiber has infinite image in every infinite quotient. -/
theorem infinite_image (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (D : Subgroup G) [D.Normal] (hi : ¬ D.FiniteIndex) (a : G) :
    ¬ ((QuotientGroup.mk' D) '' values x y a).Finite := by
  have := (PC.residual_bound_of_step PC.step h gen).1
  let f := QuotientGroup.mk' D
  have sur : Function.Surjective f := QuotientGroup.mk'_surjective D
  rw [values_image f sur, ← generators (five_of_surjective h f sur)
    (generated_of_surjective gen f sur)]
  exact fun fin => hi (finiteIndex_iff_finite_quotient.mpr fin)

end Burnside.Fibers

end Burnside5
