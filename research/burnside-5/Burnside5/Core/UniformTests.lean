-- Burnside5/Core/UniformTests.lean
import Burnside5.Core.SingleShear

namespace Burnside5

/-!
A finite family of words drawn from the one-shear set works simultaneously
for all marked two-generator groups of exponent dividing five. This is an
existence result. It does not enumerate the finite family.
-/
namespace Burnside.SingleShear
open Subgroup Residual
universe u

variable {G : Type u} [Group G]

private theorem finite_support {s : Set G} {z : G} (h : z ∈ closure s) :
    ∃ t : Set G, t.Finite ∧ t ⊆ s ∧ z ∈ closure t := by
  induction h using closure_induction with
  | mem a ha => exact ⟨{a},Set.finite_singleton _,Set.singleton_subset_iff.mpr ha,
      subset_closure (Set.mem_singleton _)⟩
  | one => exact ⟨∅,Set.finite_empty, Set.empty_subset _, Subgroup.one_mem _⟩
  | mul _ _ _ _ ih jh =>
    obtain ⟨t,ht,st,mt⟩ := ih
    obtain ⟨v,hv,sv,mv⟩ := jh
    exact ⟨t ∪ v,ht.union hv,Set.union_subset st sv,
      (closure (t ∪ v)).mul_mem (closure_mono Set.subset_union_left mt)
        (closure_mono Set.subset_union_right mv)⟩
  | inv _ _ ih =>
    obtain ⟨t,ht,st,mt⟩ := ih
    exact ⟨t,ht,st,(closure t).inv_mem mt⟩

private theorem finite_support_family {s t : Set G} (hs : s.Finite) (h : s ⊆ closure t) :
    ∃ r : Set G, r.Finite ∧ r ⊆ t ∧ s ⊆ closure r := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨∅,Set.finite_empty,Set.empty_subset _,Set.empty_subset _⟩
  | @insert a s _ _ ih =>
    obtain ⟨v,hv,sv,mv⟩ := finite_support (h (Set.mem_insert a s))
    obtain ⟨r,hr,sr,mr⟩ := ih ((Set.subset_insert a s).trans h)
    refine ⟨v ∪ r,hv.union hr,Set.union_subset sv sr,?_⟩
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · exact closure_mono Set.subset_union_left mv
    · exact closure_mono Set.subset_union_right (mr hw)

/-- Finitely many members generate the same subgroup as the full test set. -/
theorem finite_subfamily (five : Five G) {x y : G} (gen : closure ({x,y} : Set G) = ⊤) :
    ∃ s : Set G, s.Finite ∧ s ⊆ tests x y ∧ closure s = closure (tests x y) := by
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have := quotient_finite five gen
  have : (closure (tests x y)).FiniteIndex := finiteIndex_of_finite_quotient
  obtain ⟨t,he,ht⟩ := (Subgroup.fg_iff _).mp
    ((Group.fg_iff_subgroup_fg (closure (tests x y))).mp inferInstance)
  obtain ⟨s,hs,sub,h⟩ := finite_support_family ht ((closure_le _).mp he.le)
  exact ⟨s,hs,sub,le_antisymm (closure_mono sub) (he ▸ (closure_le _).mpr h)⟩

/-- A fixed finite list can be used in every marked group, with no numerical
bound on conjugacy classes and no finite-quotient table assumption. -/
theorem uniform_finite_tests :
    ∃ s : Set Free.B, s.Finite ∧ s ⊆ tests Free.x Free.y ∧
      ∀ (H : Type u) [Group H] (five : Five H) (x y : H),
        closure ({x,y} : Set H) = ⊤ →
        (Finite H ↔ ∀ z ∈ s, (conjugatesOf (Free.lift five x y z)).Finite) := by
  obtain ⟨s,hs,sub,e⟩ := finite_subfamily Free.five Free.generated
  refine ⟨s,hs,sub,?_⟩
  intro H _ five x y gen
  constructor
  · intro _ _ _
    exact Set.toFinite _
  intro h
  let f := Free.lift five x y
  have sur : Function.Surjective f :=
    MonoidHom.range_eq_top.mp ((Free.range_lift five x y).trans gen)
  have incl : closure (tests Free.x Free.y) ≤ (FC.radical H).comap f := by
    rw [← e]
    apply (closure_le _).mpr
    intro z hz
    change f z ∈ FC.radical H
    rw [FC.radical_iff_finiteIndex five, FC.finiteIndex_iff_finite_conjugates]
    exact h z hz
  apply (finite_iff_fc five gen).mpr
  rintro _ ⟨a,b,p,rfl⟩
  have p' : Allowed (f Free.x) (f Free.y) a b := by simpa [f] using p
  obtain ⟨i,j,q,rfl,rfl⟩ := allowed_preimage f sur p'
  rw [← Law.map_omega, ← FC.finiteIndex_iff_finite_conjugates, ← FC.radical_iff_finiteIndex five]
  exact incl (subset_closure ⟨i,j,q,rfl⟩)

end Burnside.SingleShear

end Burnside5
