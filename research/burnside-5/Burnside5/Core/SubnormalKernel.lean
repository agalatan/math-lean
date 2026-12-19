-- Burnside5/Core/SubnormalKernel.lean
import Burnside5.Core.FiberFinite

namespace Burnside5

namespace Burnside.JI
open Subgroup Residual
variable {G : Type} [Group G] [Group.FG G] [(K G).FiniteIndex]

/-- Every subnormal subgroup of infinite index lies in the kernel
of an infinite just-infinite quotient. -/
theorem subnormal_kernel (h : Five G) {H : Subgroup G} (sub : H.IsSubnormal)
    (hi : ¬ H.FiniteIndex) : ∃ D : Subgroup G, Kernel D ∧ H ≤ D := by
  induction sub with
  | top => exact (hi inferInstance).elim
  | step H T le _ nor ih =>
    by_cases t : T.FiniteIndex
    · have norm : K G ≤ normalizer (H : Set G) :=
        (K_le T).trans ((normal_subgroupOf_iff_le_normalizer le).mp nor)
      have ne : H.subgroupOf (K G) ≠ ⊤ := fun e => hi (finiteIndex_of_le (subgroupOf_eq_top.mp e))
      obtain ⟨M,hm,ml⟩ := maximal_extension _ (normal_subgroupOf_of_le_normalizer norm) ne
      obtain ⟨D,hd,_,lift⟩ := extension h hm
      refine ⟨D,hd,(lift H).mpr ?_⟩
      have small : ⁅H,K G⁆ ≤ H := by
        apply commutator_le.mpr
        intro a ha b hb
        have r := (mem_normalizer_iff.mp (norm hb) a⁻¹).mp (H.inv_mem ha)
        rw [commutatorElement_def,mul_assoc,mul_assoc]
        rw [mul_assoc] at r
        exact H.mul_mem ha r
      have m := Subgroup.map_mono (f := (K G).subtype) ml
      rw [subgroupOf_map_subtype] at m
      exact (le_inf small (commutator_le_right H _)).trans m
    obtain ⟨D,hd,td⟩ := ih t
    exact ⟨D,hd,le.trans td⟩

/-- For subnormal subgroups the normal closure preserves infinite index. -/
theorem subnormal_index (h : Five G) {H : Subgroup G} (sub : H.IsSubnormal) :
    (normalClosure (H : Set G)).FiniteIndex ↔ H.FiniteIndex := by
  refine ⟨fun hn => ?_,fun _ => finiteIndex_of_le (H := H) subset_normalClosure⟩
  by_contra hi
  obtain ⟨D,hd,le⟩ := subnormal_kernel h sub hi
  have := hd.1
  exact hd.2.1 (finiteIndex_of_le (H := normalClosure (H : Set G)) (normalClosure_le_normal le))

end Burnside.JI

end Burnside5
