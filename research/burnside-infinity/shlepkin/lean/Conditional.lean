import JLine
import Catalogue

/-! Exact height rewrite of the word and a conditional consequence.
The first equality holds in an arbitrary group. The final theorem gives
necessary conditions for simultaneous infinitude and vanishing of J₂. -/
namespace Burnside5.Burnside.Shlepkin
open Subgroup
def interleave {G : Type*} [Group G] (x y z : G) : G :=
  (z*y⁻¹*x⁻¹*y⁻¹*y⁻¹) * (z*y*x⁻¹*y) * (z*y⁻¹*y⁻¹*x⁻¹*y⁻¹) *
    (z*x⁻¹*y*y) * (z*y*y*x⁻¹)

theorem height {G : Type*} [Group G] (a b : G) :
    J1Half.eval a b ImageComm.J2 =
      interleave b (a*b*a⁻¹) (a^2*b*(a^2)⁻¹) := by
  simp only [ImageComm.J2, J1Half.eval_cons, J1Half.eval_nil, J1Half.val,
    interleave, pow_two, inv_inv, mul_inv_rev, mul_assoc, mul_one, inv_mul_cancel_left]

open Ratio in
theorem necessary (h : Infinite Free.B)
    (j : J1Half.eval Free.x Free.y ImageComm.J2 = 1) :
    (¬ PairLaw.NewRows) ∧ (∀ d e : ℤ, line Free.x Free.y d e = 1) ∧
    ∀ s i j k : ℤ, i % 5 ≠ j % 5 → j % 5 ≠ k % 5 → i % 5 ≠ k % 5 →
      Infinite (closure ({entry Free.x Free.y s i, entry Free.x Free.y s j,
        entry Free.x Free.y s k} : Set Free.B)) ∧
      Infinite (closure ({entry Free.x Free.y i s, entry Free.x Free.y j s,
        entry Free.x Free.y k s} : Set Free.B)) := by
  refine ⟨PairLaw.excluded h, fun d e => (Ratio.free_iff d e).mp j,
    array_infinite Free.five Free.x Free.y ?_⟩
  rw [Free.generated]
  exact Infinite.of_injective (fun z : Free.B => (⟨z,mem_top z⟩ : (⊤ : Subgroup Free.B)))
    (fun _ _ e => congrArg Subtype.val e)

#print axioms height
#print axioms necessary
end Burnside5.Burnside.Shlepkin
