-- group-betti/GroupBetti/OneVirtual.lean
import Mathlib.GroupTheory.SpecificGroups.VirtuallyCyclic

/-! # A finite-index cyclic subgroup witnesses virtual cyclicity -/
namespace GroupBetti.MW.Ends
variable {G : Type*} [Group G]

theorem virtually_cyclic (h : ∃ t : G, (Subgroup.zpowers t).FiniteIndex) :
    Group.IsVirtuallyCyclic G := by
  obtain ⟨t,ht⟩ := h
  exact ⟨Subgroup.zpowers t, inferInstance, ht⟩

end GroupBetti.MW.Ends
