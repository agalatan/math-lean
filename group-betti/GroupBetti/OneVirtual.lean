-- group-betti/GroupBetti/OneVirtual.lean
import Mathlib.GroupTheory.SpecificGroups.VirtuallyCyclic

/-! # Finite-index cyclic subgroups and virtual nilpotence -/
namespace GroupBetti.MW.Ends
variable {G : Type*} [Group G]

theorem virtually_cyclic (h : ∃ t : G, (Subgroup.zpowers t).FiniteIndex) :
    Group.IsVirtuallyCyclic G := by
  obtain ⟨t,ht⟩ := h
  exact ⟨Subgroup.zpowers t, inferInstance, ht⟩

theorem virtually_nilpotent (h : ∃ t : G, (Subgroup.zpowers t).FiniteIndex) :
    Group.IsVirtuallyNilpotent G := by
  have := virtually_cyclic h
  exact Group.IsVirtuallyCyclic.isVirtuallyNilpotent

theorem finite_cyclic (G : Type*) [Group G] [Finite G] :
    ∃ t : G, (Subgroup.zpowers t).FiniteIndex :=
  ⟨1, inferInstance⟩

end GroupBetti.MW.Ends
