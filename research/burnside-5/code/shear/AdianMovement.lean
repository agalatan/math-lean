-- codex-8e3d, #637
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Data.Set.Finite.Lattice

/-! A finite list of comparisons, uniform over the transitive actions.
The application to the Adian subgroup uses the separate Engel and density inputs. -/
namespace AdianMovement

open Subgroup

variable {M : Type*} [Group M]

def translate (d s : M) : M := s * d * s⁻¹

private theorem finite_part {d z : M} (h : z ∈ normalClosure ({d} : Set M)) :
    ∃ S : Set M, S.Finite ∧ z ∈ closure (translate d '' S) := by
  change z ∈ closure (Group.conjugatesOfSet ({d} : Set M)) at h
  induction h using closure_induction with
  | mem a ha =>
    obtain ⟨b,hb,e⟩ := Group.mem_conjugatesOfSet_iff.mp ha
    obtain rfl : b = d := hb
    obtain ⟨s,rfl⟩ := isConj_iff.mp e
    exact ⟨{s},Set.finite_singleton _,subset_closure ⟨s,Set.mem_singleton _,rfl⟩⟩
  | one => exact ⟨∅,Set.finite_empty,one_mem _⟩
  | inv _ _ ih =>
    obtain ⟨S,hS,hx⟩ := ih
    exact ⟨S,hS,inv_mem hx⟩
  | mul _ _ _ _ i j =>
    obtain ⟨S,hS,hx⟩ := i
    obtain ⟨T,hT,hy⟩ := j
    refine ⟨S ∪ T,hS.union hT,?_⟩
    rw [Set.image_union]
    exact mul_mem (closure_mono Set.subset_union_left hx)
      (closure_mono Set.subset_union_right hy)

theorem finite_translates [Group.FG M] {d : M}
    (gen : normalClosure ({d} : Set M) = ⊤) :
    ∃ S : Set M, S.Finite ∧ closure (translate d '' S) = ⊤ := by
  obtain ⟨A,hA,hf⟩ := Group.fg_iff.mp (inferInstance : Group.FG M)
  have aux (u : Set M) (hu : u.Finite) :
      ∃ S : Set M, S.Finite ∧ u ⊆ closure (translate d '' S) := by
    induction u, hu using Set.Finite.induction_on with
    | empty => exact ⟨∅,Set.finite_empty,Set.empty_subset _⟩
    | @insert a u _ _ ih =>
      obtain ⟨S,hS,ha⟩ := finite_part
        (show a ∈ normalClosure ({d} : Set M) by rw [gen]; trivial)
      obtain ⟨T,hT,ht⟩ := ih
      refine ⟨S ∪ T,hS.union hT,?_⟩
      rw [Set.image_union]
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · exact closure_mono Set.subset_union_left ha
      · exact closure_mono Set.subset_union_right (ht hz)
  obtain ⟨S,fS,hs⟩ := aux A hf
  exact ⟨S,fS,top_unique (hA.ge.trans ((closure_le _).mpr hs))⟩

variable {X : Type*} [MulAction M X] [MulAction.IsPretransitive M X]

theorem some_move [Nontrivial X] {d : M} {S : Set M}
    (gen : closure (translate d '' S) = ⊤) (p : X) :
    ∃ s ∈ S, d • (s⁻¹ • p) ≠ s⁻¹ • p := by
  by_contra! h
  have fix : closure (translate d '' S) ≤ MulAction.stabilizer M p := by
    refine (closure_le _).mpr ?_
    rintro _ ⟨s,hs,rfl⟩
    change translate d s • p = p
    rw [translate,mul_smul,mul_smul,h s hs,smul_inv_smul]
  obtain ⟨z,hz⟩ := exists_ne p
  obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq M p z
  exact hz ((MulAction.mem_stabilizer_iff).mp (fix (gen.symm ▸ mem_top g)))

theorem infinite_support [Infinite X] {d : M} [Group.FG M]
    (gen : normalClosure ({d} : Set M) = ⊤) :
    {z : X | d • z ≠ z}.Infinite := by
  obtain ⟨S,hS,e⟩ := finite_translates gen
  intro small
  have hf : (⋃ s ∈ S, (fun z : X => s • z) '' {z : X | d • z ≠ z}).Finite :=
    hS.biUnion fun s _ => small.image (fun z => s • z)
  apply (Set.infinite_univ : (Set.univ : Set X).Infinite)
  apply hf.subset
  intro p _
  obtain ⟨s,hs,h⟩ := some_move e p
  exact Set.mem_iUnion₂.mpr ⟨s,hs,s⁻¹ • p,h,smul_inv_smul _ _⟩

#print axioms finite_translates
#print axioms some_move
#print axioms infinite_support

end AdianMovement
