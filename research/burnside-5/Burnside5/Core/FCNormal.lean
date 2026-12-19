-- Burnside5/Core/FCNormal.lean
import Burnside5.Core.Residual

namespace Burnside5

/-!
For a torsion group, a finite family of elements having finite conjugacy
classes lies in a finite normal subgroup. Only the characterization by the
centralizer of the finite residual needs the residual to have finite index.
-/

namespace Burnside.FC

open Subgroup

variable {B : Type*} [Group B]

theorem finiteIndex_iff_finite_conjugates (x : B) :
    (centralizer ({x} : Set B)).FiniteIndex ↔ (conjugatesOf x).Finite := by
  rw [finiteIndex_iff, index_centralizer_eq_ncard]
  exact ⟨Set.finite_of_ncard_ne_zero, fun h =>
    Nat.ne_of_gt ((Set.ncard_pos h).mpr ⟨x, IsConj.refl x⟩)⟩

/-- Finite normal closure for any finite family of FC elements, even in a
torsion group of unbounded exponent. -/
theorem finite_normalClosure (tor : IsMulTorsion B) {s : Set B} (hs : s.Finite)
    (h : ∀ x ∈ s, (centralizer ({x} : Set B)).FiniteIndex) :
    Finite (normalClosure s) := by
  let t := Group.conjugatesOfSet s
  let N := normalClosure s
  have ht : t.Finite := hs.biUnion (fun x hx =>
    (finiteIndex_iff_finite_conjugates x).mp (h x hx))
  have : Finite t := ht.to_subtype
  have htidx : (centralizer t).FiniteIndex := by
    rw [centralizer_eq_iInf, ← iInf_subtype'']
    apply finiteIndex_iInf
    intro y
    obtain ⟨x, hx, e⟩ := Group.mem_conjugatesOfSet_iff.mp y.property
    rw [finiteIndex_iff_finite_conjugates, ← e.conjugatesOf_eq]
    exact (finiteIndex_iff_finite_conjugates x).mp (h x hx)
  have hc : (centralizer (N : Set B)).FiniteIndex := by
    change (centralizer (closure t : Set B)).FiniteIndex
    rwa [centralizer_closure]
  have hz : (center N).FiniteIndex := by
    apply finiteIndex_of_le (H := (centralizer (N : Set B)).subgroupOf N)
    intro z hZ
    exact mem_center_iff.mpr (fun k => Subtype.ext (mem_centralizer_iff.mp
      (show z.val ∈ centralizer (N : Set B) from hZ) k.val k.property))
  have : Group.FG N := (Group.fg_iff_subgroup_fg N).mpr
    ((Subgroup.fg_iff N).mpr ⟨t, rfl, ht⟩)
  let : CommGroup (center N) := Group.commGroupOfCenterEqTop
    (center_eq_top_iff.mpr inferInstance)
  have fz : Finite (center N) := CommGroup.finite_of_fg_isMulTorsion _
    ((tor.subgroup N).subgroup _)
  exact (finite_iff_finite_and_finiteIndex (center N)).mpr ⟨fz, hz⟩

theorem in_finite_normal (five : Five B) (x : B)
    [(centralizer ({x} : Set B)).FiniteIndex] :
    ∃ M : Subgroup B, M.Normal ∧ Finite M ∧ x ∈ M := by
  exact ⟨normalClosure {x}, inferInstance,
    finite_normalClosure (Residual.torsion_of_five five) (Set.finite_singleton x)
      (by rintro _ rfl; infer_instance), subset_normalClosure (Set.mem_singleton x)⟩

end Burnside.FC

namespace Burnside.Residual

open Subgroup
variable {B : Type*} [Group B]

theorem mem_C_of_finiteIndex {x : B} (h : (centralizer ({x} : Set B)).FiniteIndex) :
    x ∈ C B :=
  mem_centralizer_iff.mpr fun _ hy => (mem_centralizer_singleton_iff.mp (K_le _ hy)).eq

theorem mem_C_iff_finiteIndex [(K B).FiniteIndex] {x : B} :
    x ∈ C B ↔ (centralizer ({x} : Set B)).FiniteIndex :=
  ⟨fun h => finiteIndex_of_le (H := K B) fun g hg =>
    mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp h g hg), mem_C_of_finiteIndex⟩

theorem mem_C_iff_fc [(K B).FiniteIndex] {x : B} : x ∈ C B ↔ (conjugatesOf x).Finite :=
  mem_C_iff_finiteIndex.trans (FC.finiteIndex_iff_finite_conjugates x)

theorem finite_normalClosure_of_subset_C [(K B).FiniteIndex] (five : Five B)
    {s : Set B} (hs : s.Finite) (h : s ⊆ C B) : Finite (normalClosure s) :=
  FC.finite_normalClosure (torsion_of_five five) hs (fun _ hx => mem_C_iff_finiteIndex.mp (h hx))

end Burnside.Residual

end Burnside5
