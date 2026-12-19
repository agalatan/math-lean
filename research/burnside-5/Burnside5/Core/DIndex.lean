-- Burnside5/Core/DIndex.lean
import Burnside5.Core.Triangle
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Subgroup.Centralizer

namespace Burnside5

/-!
The precise finite-index inputs needed from the three coset computations.
The centralizer inclusions are proved here from the four triangles.
-/
namespace Burnside.Triangle
open Subgroup

variable {G : Type*} [Group G] {a b d e : G}

/-- Six words used to initialize a coset table at the base row. -/
def D (a b d e : G) : Subgroup G :=
  closure ({a,b,cm a d,cm b d,cm a e,cm b e} : Set G)

theorem D_le (p : Tri a b d) (r : Tri a b e) :
    D a b d e ≤ Subgroup.centralizer ({cm a b} : Set G) := by
  apply (closure_le _).mpr
  intro z hz
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  exact mem_centralizer_singleton_iff.mpr (centralizer p r hz).symm

theorem finiteIndex_commutator (p : Tri a b d) (r : Tri a b e)
    (hi : (D a b d e).FiniteIndex) :
    (Subgroup.centralizer ({cm a b} : Set G)).FiniteIndex :=
  finiteIndex_of_le (D_le p r)

/-- Finite index is enough, independent of the particular numerical bounds. -/
structure Tables (a b d e : G) : Prop where
  first : (D a b d e).FiniteIndex
  second : (D a d b e).FiniteIndex
  third : (D a e b d).FiniteIndex

theorem Square.centralizer_indices (h : Square a b d e) (idx : Tables a b d e) :
    (Subgroup.centralizer ({cm a b} : Set G)).FiniteIndex ∧
    (Subgroup.centralizer ({cm a d} : Set G)).FiniteIndex ∧
    (Subgroup.centralizer ({cm a e} : Set G)).FiniteIndex :=
  ⟨finiteIndex_commutator h.abd h.abe idx.first,
   finiteIndex_commutator h.abd.last_two h.ade idx.second,
   finiteIndex_commutator h.abe.last_two h.ade.last_two idx.third⟩

end Burnside.Triangle

end Burnside5
