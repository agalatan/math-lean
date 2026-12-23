import Audit7.Criterion
import Burnside5.Core.EngelCriterion

/- The forward implication uses the repository's PC checks.
   For a separate, kernel-only test, see Audit7.Criterion. -/
namespace Wheel125.Mirror
open BurnsideFrontier Subgroup
open Burnside5.Burnside.Engel

theorem agreed {G : Type} [Group G] (x y : G) (n : ℕ) :
    E x y n = seq x y n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [E,ih,seq]; rfl

theorem at_six (i : ℕ) : Finite Burnside25 ↔ probe b25A b25B 6 i = 1 := by
  constructor
  · intro h
    have e (x y : Burnside25) : E x y 6 = 1 := by
      rw [agreed]
      exact (pair_iff_six burnside25_exponent_five x y).mp (by infer_instance)
    simp [probe,entry,e,cj,mid]
  · exact ordinary (n:=5) (i:=i)

#print axioms at_six
#print axioms ordinary
end Wheel125.Mirror
