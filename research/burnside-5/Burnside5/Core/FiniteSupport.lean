-- Burnside5/Core/FiniteSupport.lean
import Burnside5.Core.Base
import Mathlib.GroupTheory.Finiteness

namespace Burnside5

namespace Burnside.Fibers
open Subgroup
variable {R : Type} [Group R] {s : Set R}

private theorem element_support {x : R} (h : x ∈ normalClosure s) :
    ∃ t : Set R, t ⊆ s ∧ t.Finite ∧ x ∈ normalClosure t := by
  change x ∈ closure (Group.conjugatesOfSet s) at h
  induction h using Subgroup.closure_induction with
  | mem z hz =>
    obtain ⟨y,hy,hzy⟩ := Group.mem_conjugatesOfSet_iff.mp hz
    exact ⟨{y},Set.singleton_subset_iff.mpr hy,Set.finite_singleton _,
      conjugatesOfSet_subset_normalClosure (Group.mem_conjugatesOfSet_iff.mpr
        ⟨y,Set.mem_singleton _,hzy⟩)⟩
  | one => exact ⟨∅,Set.empty_subset _,Set.finite_empty,one_mem _⟩
  | inv _ _ ih =>
    obtain ⟨t,ht,ft,hx⟩ := ih
    exact ⟨t,ht,ft,inv_mem hx⟩
  | mul _ _ _ _ h₁ h₂ =>
    obtain ⟨u,hu,fu,hx⟩ := h₁
    obtain ⟨v,hv,fv,hy⟩ := h₂
    exact ⟨u ∪ v,Set.union_subset hu hv,fu.union fv,
      mul_mem (normalClosure_mono Set.subset_union_left hx)
        (normalClosure_mono Set.subset_union_right hy)⟩

/-- A normal generating set of a finitely generated group contains a
finite normal generating subset. -/
theorem finite_support [Group.FG R] (hs : normalClosure s = ⊤) :
    ∃ t : Set R, t ⊆ s ∧ t.Finite ∧ normalClosure t = ⊤ := by
  have aux (a : Set R) (ha : a.Finite) :
      ∃ t : Set R, t ⊆ s ∧ t.Finite ∧ a ⊆ normalClosure t := by
    induction a, ha using Set.Finite.induction_on with
    | empty => exact ⟨∅,Set.empty_subset _,Set.finite_empty,Set.empty_subset _⟩
    | @insert x a _ _ ih =>
      obtain ⟨u,hu,fu,hx⟩ := element_support (show x ∈ normalClosure s by rw [hs]; trivial)
      obtain ⟨v,hv,fv,ha⟩ := ih
      refine ⟨u ∪ v,Set.union_subset hu hv,fu.union fv,?_⟩
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · exact normalClosure_mono Set.subset_union_left hx
      · exact normalClosure_mono Set.subset_union_right (ha hz)
  obtain ⟨a,gen,fa⟩ := Group.fg_iff.mp (inferInstance : Group.FG R)
  obtain ⟨t,ht,ft,ha⟩ := aux a fa
  exact ⟨t,ht,ft,top_unique (gen.ge.trans ((closure_le _).mpr ha))⟩

end Burnside.Fibers

end Burnside5
