-- Burnside5/Core/JIWord.lean
import Burnside5.Core.JIBijection
import Burnside5.Core.Detection

namespace Burnside5

/-!
For a set of elements of the residual, killing its ambient conjugates
gives a finite quotient exactly when its conjugates by the residual
already generate the residual. In particular, this applies to adding
the single ordinary relation Ω.
-/

namespace Burnside.JI
open Subgroup Residual

variable {G : Type*} [Group G] [Group.FG G] [(K G).FiniteIndex]

theorem ambient_iff_internal (five : Five G) (s : Set (K G)) :
    Finite (G ⧸ normalClosure ((K G).subtype '' s)) ↔ normalClosure s = ⊤ := by
  let L := normalClosure ((K G).subtype '' s)
  constructor
  · intro fin
    have : L.FiniteIndex := finiteIndex_of_finite_quotient
    by_contra h
    obtain ⟨M,hm,le⟩ := maximal_extension _ (normalClosure_normal (s := s)) h
    obtain ⟨D,hd,e,_⟩ := extension five hm
    have := hd.1
    have sub : (K G).subtype '' s ⊆ D := by
      rintro _ ⟨z,hz,rfl⟩
      change z ∈ D.subgroupOf (K G)
      rw [e]
      exact le (subset_normalClosure hz)
    exact hd.2.1 (finiteIndex_of_le (H := L) (normalClosure_le_normal sub))
  · intro h
    have sub : s ⊆ L.subgroupOf (K G) :=
      fun z hz => subset_normalClosure ⟨z,hz,rfl⟩
    have le : normalClosure s ≤ L.subgroupOf (K G) :=
      normalClosure_le_normal sub
    rw [h] at le
    have := finiteIndex_of_le (subgroupOf_eq_top.mp (top_unique le))
    exact finiteIndex_iff_finite_quotient.mp this

theorem single_relation (five : Five G) (w : K G) :
    Finite (G ⧸ normalClosure ({w.val} : Set G)) ↔
      normalClosure ({w} : Set (K G)) = ⊤ := by
  simpa only [Set.image_singleton, Subgroup.subtype_apply] using
    ambient_iff_internal five ({w} : Set (K G))

omit [(K G).FiniteIndex] in
theorem quotient_finite_iff_detected (w : G) :
    Finite (G ⧸ normalClosure ({w} : Set G)) ↔ ∀ D : Subgroup G, Kernel D → w ∉ D := by
  constructor
  · intro _ D h hw
    have := h.1
    have : (normalClosure {w}).FiniteIndex := finiteIndex_of_finite_quotient
    exact h.2.1 (finiteIndex_of_le (H := normalClosure {w})
      (normalClosure_le_normal (Set.singleton_subset_iff.mpr hw)))
  · intro h
    by_contra hf
    obtain ⟨D,le,hd⟩ := exists_maximal_infinite_index (normalClosure {w}) inferInstance
      (fun hi => hf (finiteIndex_iff_finite_quotient.mp hi))
    exact h D hd (le (subset_normalClosure (Set.mem_singleton _)))

/-- This equivalence does not assume the ordinary one-relator quotient is finite. -/
theorem omega_ordinary_iff :
    Finite (Free.B ⧸ NormalWord.P) ↔ Detection.U = ⊤ := by
  have := restricted_bound.1
  exact single_relation Free.five Detection.w

theorem omega_ordinary_iff_detected :
    Finite (Free.B ⧸ NormalWord.P) ↔
      ∀ D : Subgroup Free.B, Kernel D → Words.omega Free.x Free.y ∉ D :=
  quotient_finite_iff_detected _

end Burnside.JI

end Burnside5
