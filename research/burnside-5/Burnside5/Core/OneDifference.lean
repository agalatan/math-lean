-- Burnside5/Core/OneDifference.lean
import Burnside5.Core.UniversalColoring

namespace Burnside5

namespace Burnside.Fibers
open Subgroup Residual LF JI
variable {G : Type} [Group G] {x y : G}

/-- One commutator survives any prescribed finite family of infinite
quotients. The kernels may even be subnormal of infinite index. -/
theorem simultaneous (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (s : Set (Subgroup G)) (fin : s.Finite)
    (sub : ∀ D ∈ s, D.IsSubnormal) (hi : ∀ D ∈ s, ¬ D.FiniteIndex) :
    ∃ k ∈ K G, ∀ D ∈ s, cm x (cj x k) ∉ D := by
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have := (PC.residual_bound_of_step PC.step h gen).1
  let : Fintype s := fin.fintype
  obtain ⟨k,hk,out⟩ := avoid_cosets h (generator h gen) (generator h gen) 1
    (fun D : s => D.val) (fun D => sub _ D.property) (fun D => hi _ D.property)
    _ (Set.finite_singleton 1)
  exact ⟨k,hk,fun D hd => by
    simpa only [inv_one,one_mul,mul_one] using out ⟨D,hd⟩ 1 (Set.mem_singleton _)⟩

/-- Finitely many just-infinite kernels suffice for one ordinary
relative relator, already of the form [x,x^k]. -/
theorem one_difference (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (fin : {D : Subgroup G | Kernel D}.Finite) :
    ∃ k ∈ K G, normalClosure ({cm x (cj x k)} : Set G) = K G := by
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  obtain ⟨k,hk,out⟩ := simultaneous h gen _ fin (fun D hd => hd.1.isSubnormal)
    (fun D hd => hd.2.1)
  let z := cm x (cj x k)
  have f : Finite (G ⧸ normalClosure ({z} : Set G)) :=
    (quotient_finite_iff_detected z).mpr out
  have : (normalClosure ({z} : Set G)).FiniteIndex := finiteIndex_of_finite_quotient
  have mem : z ∈ K G := by
    change z ∈ (K G : Set G)
    have e := shift_mem x x 1 ⟨k,hk,rfl⟩
    simpa only [z,cm,cj,mul_one,inv_one,one_mul,inv_mul_cancel,inv_inv] using e
  exact ⟨k,hk,le_antisymm (normalClosure_le_normal (Set.singleton_subset_iff.mpr mem)) (K_le _)⟩

theorem new_kernel (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (fail : ∀ k ∈ K G, ¬ Finite (G ⧸ normalClosure ({cm x (cj x k)} : Set G)))
    (s : Set (Subgroup G)) (fin : s.Finite) (ker : ∀ D ∈ s, Kernel D) :
    ∃ k ∈ K G, ∃ A : Subgroup G, Kernel A ∧ A ∉ s ∧ cm x (cj x k) ∈ A ∧
      ∀ D ∈ s, cm x (cj x k) ∉ D := by
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  obtain ⟨k,hk,out⟩ := simultaneous h gen s fin (fun D hd => (ker _ hd).1.isSubnormal)
    (fun D hd => (ker _ hd).2.1)
  have lose := mt (quotient_finite_iff_detected _).mpr (fail k hk)
  push Not at lose
  obtain ⟨A,ha,e⟩ := lose
  exact ⟨k,hk,A,ha,fun m => out A m e,e,out⟩

end Burnside.Fibers

end Burnside5
