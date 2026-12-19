-- Burnside5/Directions/TheoremOne.lean
import Burnside5.Directions.Projective
import Burnside5.Directions.Close

namespace Burnside.Directions
open Burnside.Magnus

/-- The projective index counts every nonzero vector once and omits the origin. -/
theorem partition (x y : Positive.K) :
    ((List.finRange 6).filter (fun i => onLine i x y)).length =
      if x = 0 ∧ y = 0 then 0 else 1 := by
  let check := fun a b : Fin 5 =>
    ((List.finRange 6).filter (fun i => onLine i a b)).length ==
      (if (show Positive.K from a) = 0 ∧ (show Positive.K from b) = 0 then 0 else 1)
  have H : (List.finRange 5).all (fun a =>
      (List.finRange 5).all (fun b => check a b)) = true := by
    unfold check
    decide +kernel
  simp only [List.all_eq_true,List.mem_finRange,true_implies] at H
  exact eq_of_beq (H x y)

theorem distinct (l : List N12) : (occupied l).Nodup :=
  (List.nodup_finRange 6).filter _

theorem mem_occupied (l : List N12) (i : Fin 6) :
    i ∈ occupied l ↔ ∃ g ∈ l, onLine i (coordinate false g) (coordinate true g) = true := by
  simp [occupied,used]


/-- Theorem 1. In N₁₂ every list of fifth powers representing the image
of the fifty-letter word occupies at least five projective lines.
No bound on the number of roots is assumed. -/
theorem theorem_one (l : List N12)
    (h : FreeBridge.powers l = project FreeBridge.target) :
    5 ≤ (occupied l).length :=
  from_unique FiniteTest.five l h

/-- The same conclusion for words representing a product through
any class d at least twelve, using their images in N₁₂. -/
theorem higher {d : ℕ} (hd : 12 ≤ d) (l : List G) (h : rel d l) :
    5 ≤ (occupied (l.map project)).length :=
  theorem_one _ ((represents l).mpr
    ((⊤ : Subgroup G).lowerCentralSeries_antitone hd h))

theorem exact_product (l : List G) (h : FreeBridge.powers l = FreeBridge.target) :
    5 ≤ (occupied (l.map project)).length := by
  apply higher (d := 12) le_rfl
  simp [rel,h]

end Burnside.Directions

#print axioms Burnside.Directions.theorem_one
#print axioms Burnside.Directions.higher
#print axioms Burnside.Directions.exact_product
