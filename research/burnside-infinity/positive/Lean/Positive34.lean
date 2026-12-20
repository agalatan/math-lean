-- codex-2f29
import Positive
import Burnside5.Core.SecondFortyTwo

namespace Burnside5.Burnside.Positive
open Subgroup
variable {G : Type} [Group G]

/-- A positive, unequal-length identity detecting finiteness of the generated subgroup. -/
theorem finite_pair (h : Five G) (a b : G) :
    Finite (closure ({a,b} : Set G)) ↔ value a b left.toList = value a b right.toList := by
  let L := closure ({b^3*a,b^2} : Set G)
  let H := closure ({a,b} : Set G)
  have gen : H = L := by
    have hu : b^3*a ∈ L := subset_closure (by simp)
    have hv : b^2 ∈ L := subset_closure (by simp)
    have hb : b ∈ L := by
      have t := L.pow_mem hv 3
      rw [← pow_mul,show 2*3=5+1 by rfl,pow_succ,h,one_mul] at t
      exact t
    have ha : a ∈ L := by
      have t := L.mul_mem (L.inv_mem (L.pow_mem hb 3)) hu
      rwa [inv_mul_cancel_left] at t
    have x : a ∈ H := subset_closure (by simp)
    have y : b ∈ H := subset_closure (by simp)
    exact le_antisymm ((closure_le _).mpr (Set.pair_subset_iff.mpr ⟨ha,hb⟩))
      ((closure_le _).mpr (Set.pair_subset_iff.mpr
        ⟨H.mul_mem (H.pow_mem y 3) x,H.pow_mem y 2⟩))
  change Finite H ↔ _
  rw [gen]
  exact (SecondFortyTwo.pair_iff h (b^3*a) (b^2)).trans (convert_word h a b)

theorem finite_iff :
    Finite Free.B ↔ value Free.x Free.y left.toList = value Free.x Free.y right.toList := by
  rw [← finite_pair Free.five,Free.generated]
  exact ⟨fun _ => inferInstance,fun _ => Finite.of_surjective (⊤ : Subgroup Free.B).subtype
    (fun z => ⟨⟨z,mem_top z⟩,rfl⟩)⟩

theorem infinite_iff :
    Infinite Free.B ↔ value Free.x Free.y left.toList ≠ value Free.x Free.y right.toList := by
  rw [← not_finite_iff_infinite,ne_eq,← finite_iff]

#print axioms finite_pair
#print axioms finite_iff
#print axioms infinite_iff
end Burnside5.Burnside.Positive
