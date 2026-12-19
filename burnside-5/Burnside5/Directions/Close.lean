-- Burnside5/Directions/Close.lean
import Burnside5.Directions.Connect
import Burnside5.Directions.Vanishing
import Burnside5.Directions.Assemble

namespace Burnside.FiniteTest
open Burnside.Positive Magnus

theorem same_lines (i : Fin 3) : Witness.lines i = U i := by
  have H : ∀ a : Fin 3, Witness.lines a = (show Sweep.Planes from U a) := by
    decide +kernel
  exact H i

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem targets : ∀ a : Fin 3, targetTest (weights a) = true := by native_decide

theorem certificates : Certificates weights := by
  intro a
  refine ⟨?_,targetOK _ (targets a)⟩
  have h := pass_of_check _ _ (Witness.vanishing a)
  rw [same_lines] at h
  exact h

theorem five (l : List G) (h : rel 12 l) (i j : Fin 6)
    (hi : misses l i) (hj : misses l j) : i = j :=
  five_directions weights certificates l h i j hi hj

end Burnside.FiniteTest

namespace Burnside.BoundaryReduction.Connection
open Burnside.FiniteTest

/-- All the degree-twelve tests, with the three concrete witnesses fixed. -/
theorem low {H : Type} {D : Data H} {Z : H} (P : Presentation D Z) :
    DegreeTwelve D Z :=
  degree_twelve P weights certificates

theorem reduction {H : Type} {D : Data H} {Z : H} (P : Presentation D Z)
    (F : Frame) (plane : PlaneRestrictions D Z F) (elim : Eliminations D Z)
    (l : List H) (h : D.value l = Z) (w : l.length ≤ 24) : Conclusions D l :=
  assembled P weights certificates F plane elim l h w
end Burnside.BoundaryReduction.Connection
#print axioms Burnside.FiniteTest.certificates
#print axioms Burnside.FiniteTest.five
#print axioms Burnside.BoundaryReduction.Connection.reduction
