-- Burnside5/Core/AxisDifferences.lean
import Burnside5.Core.AxisConclusion

namespace Burnside5

namespace Burnside.Axis
open Subgroup Residual LF JI
variable {G : Type} [Group G]

theorem differences_le (z : G) : differences z (K G) ≤ K G := by
  apply (closure_le _).mpr
  rintro _ ⟨a,ha,rfl⟩
  rw [show cm z a = z⁻¹ * a⁻¹ * z * a by unfold cm cj; group]
  exact (K G).mul_mem ((inferInstance : (K G).Normal).conj_mem' _ (inv_mem ha) z) ha

theorem finite_iff_differences [Group.FG G] [(K G).FiniteIndex] (h : Five G) (z : G) :
    Finite (G ⧸ N z) ↔ differences z (K G) = K G := by
  constructor
  · intro hn
    let L := differences z (K G)
    have le : L ≤ K G := differences_le z
    apply le_antisymm le
    by_contra fail
    have ne : L.subgroupOf (K G) ≠ ⊤ := mt subgroupOf_eq_top.mp fail
    obtain ⟨M,hm,ml⟩ := maximal_extension _ (differences_normal z (K G)) ne
    obtain ⟨D,hd,_,eq⟩ := extension h hm
    apply (quotient_finite_iff_detected z).mp hn D hd
    suffices closure ({z} : Set G) ≤ D from this (subset_closure (Set.mem_singleton _))
    apply (eq _).mpr
    let U := M.map (K G).subtype
    have : Group.IsPerfect (K G) := perfect h
    have : U.Normal := maximal_normal_lifts h _ _ hm.1 hm.2.1 hm.2.2
    let f := QuotientGroup.mk' U
    have ker : f.ker = U := QuotientGroup.ker_mk' _
    change ⁅closure ({z} : Set G),K G⁆ ≤ U
    rw [← ker,← Subgroup.map_eq_bot_iff,Subgroup.map_commutator,
      Subgroup.commutator_eq_bot_iff_le_centralizer,map_le_iff_le_comap]
    apply (closure_le _).mpr
    apply Set.singleton_subset_iff.mpr
    apply mem_centralizer_iff.mpr
    rintro _ ⟨a,ha,rfl⟩
    have ea : cm z a ∈ L := subset_closure ⟨a,ha,rfl⟩
    have em : cm z a ∈ U := mem_map.mpr ⟨⟨_,le ea⟩,ml ea,rfl⟩
    have ev : f (cm z a) = 1 := (QuotientGroup.eq_one_iff _).mpr em
    apply cm_eq_one_iff.mp
    simpa only [cm,cj,map_inv,map_mul] using ev
  intro eq
  have le : differences z (K G) ≤ N z := by
    apply (closure_le _).mpr
    rintro _ ⟨a,_,rfl⟩
    exact (N z).mul_mem (inv_mem (mem z))
      ((inferInstance : (N z).Normal).conj_mem' _ (mem z) a)
  rw [eq] at le
  exact finiteIndex_iff_finite_quotient.mp (finiteIndex_of_le le)

theorem differences_generate (h : Five G) {x y : G} (gen : closure ({x,y} : Set G) = ⊤)
    (i : Bool) : differences (w i x y) (K G) = K G := by
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have := (PC.residual_bound_of_step PC.step h gen).1
  apply (finite_iff_differences h _).mp
  let f := QuotientGroup.mk' (N (w i x y))
  have sur : Function.Surjective f := QuotientGroup.mk'_surjective _
  apply finite (five_of_surjective h f sur) (generated_of_surjective gen f sur) (i:=i)
  rw [← mw]
  exact (QuotientGroup.eq_one_iff _).mpr (mem _)

end Burnside.Axis

end Burnside5
