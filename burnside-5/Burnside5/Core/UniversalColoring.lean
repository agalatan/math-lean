-- Burnside5/Core/UniversalColoring.lean
import Burnside5.Core.FiniteColoring

namespace Burnside5

namespace Burnside.Fibers
open Subgroup Residual Free
variable {I : Type}

theorem pairs_transfer {G : Type} [Group G] {E : Set B} (f : B →* G)
    (sur : Function.Surjective f) (c : G → I) (i : I)
    (gen : normalClosure (pairs E (c ∘ f) i) = ⊤) :
    normalClosure (pairs (f '' E) c i) = ⊤ := by
  let g : K B →* K G := (f.comp (K B).subtype).codRestrict (K G)
    (fun z => K_le_comap f z.property)
  have gs : Function.Surjective g := by
    intro z
    have mem : z.val ∈ (K B).map f := by rw [Detection.maps_K f sur]; exact z.property
    obtain ⟨k,hk,eq⟩ := mem_map.mp mem
    exact ⟨⟨k,hk⟩,Subtype.ext eq⟩
  have full : normalClosure (g '' pairs E (c ∘ f) i) = ⊤ := by
    rw [← map_normalClosure _ _ gs,gen,Subgroup.map_top,MonoidHom.range_eq_top.mpr gs]
  refine top_unique (full.ge.trans (normalClosure_mono ?_))
  rintro _ ⟨z,⟨p,hp,q,hq,cp,cq,e⟩,rfl⟩
  refine ⟨f p,⟨p,hp,rfl⟩,f q,⟨q,hq,rfl⟩,cp,cq,?_⟩
  change (f p)⁻¹ * f q = f z.val
  rw [← e,map_mul,map_inv]

/-- A single finite set works in every marked quotient, for all colorings
by the given finite palette. No effective bound on its size is asserted. -/
theorem universal_pattern (I : Type) [Fintype I] :
    ∃ E : Set B, E ⊆ cm x '' (cj x '' (K B : Set B)) ∧ E.Finite ∧
      ∀ (G : Type) [Group G] (f : B →* G), Function.Surjective f →
        ∀ c : G → I, ∃ i, normalClosure (pairs (f '' E) c i) = ⊤ := by
  obtain ⟨E,he,fe,hc⟩ := self_pattern five generated I
  refine ⟨E,he,fe,?_⟩
  intro G _ f sur c
  obtain ⟨i,hi⟩ := hc (c ∘ f)
  exact ⟨i,pairs_transfer f sur c i hi⟩

end Burnside.Fibers

end Burnside5
