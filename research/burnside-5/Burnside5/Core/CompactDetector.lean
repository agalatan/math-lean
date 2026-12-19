-- Burnside5/Core/CompactDetector.lean
import Burnside5.Core.CompactCRT
import Burnside5.Core.OneDifference

namespace Burnside5

/-!
When the maximal normal subgroups of the finite residual form a compact
space for pointwise membership, one commutator [x,x^k] normally generates
the residual, even if conjugation is restricted to the residual.
-/
namespace Burnside.Fibers
open Subgroup Residual JI
variable {G : Type} [Group G] {x y : G}

/-- The diagonal commutator, as an element of the residual. -/
def detector (x : G) (k : K G) : K G :=
  ⟨cm x (cj x k.val),by
    change cm x (cj x k.val) ∈ (K G : Set G)
    have e := shift_mem x x 1 ⟨k.val,k.property,rfl⟩
    simpa only [cm,cj,mul_one,inv_one,one_mul,inv_mul_cancel,inv_inv] using e⟩

/-- A common witness for all maximal normal subgroups of the residual. -/
theorem compact_detection (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (hc : CompactSpace (Spectrum (K G))) :
    ∃ k : K G, ∀ M : Subgroup (K G), MaxNormal M → detector x k ∉ M := by
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have := (PC.residual_bound_of_step PC.step h gen).1
  have : Group.IsPerfect (K G) := perfect h
  apply compact_avoidance hc
  · intro M hm k l he
    obtain ⟨D,hd,e,_⟩ := JI.extension h hm
    have := hd.1
    rw [← e] at he ⊢
    let f := QuotientGroup.mk' D
    have eq : f k.val = f l.val := QuotientGroup.eq.mpr he
    change (cm x (cj x k.val))⁻¹ * cm x (cj x l.val) ∈ D
    apply QuotientGroup.eq.mp
    change f (cm x (cj x k.val)) = f (cm x (cj x l.val))
    simp only [cm,cj,map_inv,map_mul,eq]
  · intro M hm
    obtain ⟨D,hd,e,_⟩ := JI.extension h hm
    obtain ⟨k,hk,out⟩ := simultaneous h gen {D} (Set.finite_singleton _)
      (by rintro _ rfl; exact hd.1.isSubnormal) (by rintro _ rfl; exact hd.2.1)
    rw [← e]
    exact ⟨⟨k,hk⟩,out _ (Set.mem_singleton _)⟩

theorem compact_internal (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (hc : CompactSpace (Spectrum (K G))) :
    ∃ k : K G, normalClosure ({detector x k} : Set (K G)) = ⊤ := by
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have := (PC.residual_bound_of_step PC.step h gen).1
  obtain ⟨k,out⟩ := compact_detection h gen hc
  refine ⟨k,?_⟩
  by_contra fail
  obtain ⟨M,hm,le⟩ := maximal_extension _ inferInstance fail
  exact out M hm (le (subset_normalClosure (Set.mem_singleton _)))

theorem compact_one_difference (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (hc : CompactSpace (Spectrum (K G))) :
    ∃ k ∈ K G, normalClosure ({cm x (cj x k)} : Set G) = K G := by
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have := (PC.residual_bound_of_step PC.step h gen).1
  obtain ⟨k,out⟩ := compact_detection h gen hc
  let z := cm x (cj x k.val)
  have f : Finite (G ⧸ normalClosure ({z} : Set G)) :=
    (quotient_finite_iff_detected z).mpr fun D hd =>
      out (D.subgroupOf (K G)) (JI.restriction h hd).1
  have : (normalClosure ({z} : Set G)).FiniteIndex := finiteIndex_of_finite_quotient
  exact ⟨k.val,k.property,le_antisymm
    (normalClosure_le_normal (Set.singleton_subset_iff.mpr (detector x k).property)) (K_le _)⟩

end Burnside.Fibers

end Burnside5
