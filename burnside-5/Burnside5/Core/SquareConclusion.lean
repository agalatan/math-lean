-- Burnside5/Core/SquareConclusion.lean
import Burnside5.Core.SquareIndex
import Burnside5.Core.Transitions
import Burnside5.Core.Free

namespace Burnside5

/-! Application of the three-square argument to the centralizer quotient. -/

namespace Burnside.Square

open Residual Subgroup

/-- No coset-index or centralizer hypotheses remain at this stage. -/
theorem finite_of_square {B : Type*} [Group B] [Group.FG B] [(K B).FiniteIndex]
    (five : Five B) {x y : B ⧸ C B}
    (gen : closure ({x, y} : Set (B ⧸ C B)) = ⊤)
    (lifts : Lifts x y) (hS : (squareSubgroup x y).lowerCentralSeries 3 = ⊥)
    (hA : Words.Ac x y = 1) : Finite B := by
  have five' : Five (B ⧸ C B) := five_of_surjective five _ (QuotientGroup.mk'_surjective _)
  have hi : (closure (six x y)).FiniteIndex := (six_index five' gen).1
  apply finite_of_cm_eq_one five gen
  exact finish lifts hS hA (centralizes_finiteIndex five (closure (six x y)))

/-- The remaining group-theoretic hypotheses in the actual free group are
    the uniform bound on finite quotients and the two square identities. -/
theorem finite_free (_hk : (K Free.B).FiniteIndex)
    (hS : (squareSubgroup (QuotientGroup.mk' (C Free.B) Free.x)
      (QuotientGroup.mk' (C Free.B) Free.y)).lowerCentralSeries 3 = ⊥)
    (hA : Words.Ac (QuotientGroup.mk' (C Free.B) Free.x)
      (QuotientGroup.mk' (C Free.B) Free.y) = 1) : Finite Free.B := by
  have gen := generated_of_surjective Free.generated _
    (QuotientGroup.mk'_surjective (C Free.B))
  have lift := pairLifts Free.five (r := Free.x) (s := Free.y)
    (fun a b => ⟨Free.subst a b, Free.lift_x _ _ _, Free.lift_y _ _ _⟩)
  exact finite_of_square Free.five gen (lift.square gen) hS hA

end Burnside.Square

end Burnside5
