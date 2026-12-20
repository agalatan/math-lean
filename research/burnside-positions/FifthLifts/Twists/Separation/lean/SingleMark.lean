-- codex-2f29, #167.
import PairTest
import Burnside5.Core.EngelCriterion
import TwistRow

/-!
Two exact pairs inside the negative list can be used as individual
commutation tests. These compare two E marks, rather than one E mark
with the 42-letter word. The reverse implication uses no twist.
-/
namespace Fifth.Kernel
open Subgroup Burnside5.Burnside Burnside5.Burnside.TwistTwoResidualAndQuotients
variable {H : Type} [Group H]

/-- Passing just one comparison of adjacent marks forces finiteness. -/
theorem finite_of_mark_edge (h : Five H) (x y : H)
    (co : Commute (cm y (cj y x)) (cj (cm y (cj y x)) (cj y x))) :
    Finite (closure ({x,y} : Set H)) := by
  rw [Set.pair_comm]
  exact (Single.adjacent h y x).mp
    ((Engel.step h y (cj y x)).mp (Fibonacci.finite_pair h co))

theorem mark_edge (h : Five H) (x y : H) (k : ℕ) (ht : TwistRow.Twist y x k) :
    Finite (closure ({x,y} : Set H)) ↔
      Commute (cm y (cj y x)) (cj (cm y (cj y x)) (cj y x)) := by
  refine ⟨?_,finite_of_mark_edge h x y⟩
  intro fin
  rw [Set.pair_comm] at fin
  rw [Triangle.cm_one_iff.mpr ((TwistRow.finite_pair_iff h y x k ht).mp fin)]
  exact Commute.one_left _

private def ew (x y : H) (s : String) : H := (s.toList.map (Short.letter x y)).prod

private theorem edge_iff (x y : H) (p q : String)
    (he : ew x y q = ew x y p * (cj y x)⁻¹) :
    Commute (checkedWord x y p) (checkedWord x y q) ↔
      Commute (cm y (cj y x)) (cj (cm y (cj y x)) (cj y x)) := by
  let e := cm y (cj y x)
  let t := ew x y p
  have ep : checkedWord x y p = cj e t⁻¹ := by
    change t * e * t⁻¹ = cj e t⁻¹
    rw [cj,inv_inv]
  have eq : checkedWord x y q = cj (cj e (cj y x)) t⁻¹ := by
    change ew x y q * e * (ew x y q)⁻¹ = _
    rw [he]
    change t * (cj y x)⁻¹ * e * (t * (cj y x)⁻¹)⁻¹ = _
    unfold cj
    group
  rw [ep,eq]
  refine ⟨fun c => ?_,fun c => Triangle.cj_comm c _⟩
  have can (v : H) : cj (cj v t⁻¹) t = v := by unfold cj; group
  simpa only [can] using Triangle.cj_comm c t

theorem two_edges (x y : H) :
    (Commute (checkedWord x y "XYXYXXyyx") (checkedWord x y "XYXYXXyx") ↔
      Commute (cm y (cj y x)) (cj (cm y (cj y x)) (cj y x))) ∧
    (Commute (checkedWord x y "yxyyXYxx") (checkedWord x y "yxyyXYxYx") ↔
      Commute (cm y (cj y x)) (cj (cm y (cj y x)) (cj y x))) := by
  constructor <;> apply edge_iff
  · change x⁻¹ * (y⁻¹ * (x⁻¹ * (y⁻¹ * (x⁻¹ * (x⁻¹ * (y * (x * 1))))))) =
      x⁻¹ * (y⁻¹ * (x⁻¹ * (y⁻¹ * (x⁻¹ * (x⁻¹ * (y * (y * (x * 1)))))))) * (cj y x)⁻¹
    unfold cj
    group
  · change y * (x * (y * (y * (x⁻¹ * (y⁻¹ * (x * (y⁻¹ * (x * 1)))))))) =
      y * (x * (y * (y * (x⁻¹ * (y⁻¹ * (x * (x * 1))))))) * (cj y x)⁻¹
    unfold cj
    group

end Fifth.Kernel

namespace Fifth.Kernel
open Subgroup Burnside5.Burnside Burnside5.Burnside.TwistTwoResidualAndQuotients
variable {H : Type} [Group H]

private theorem twist_nat (h : Five H) (x y : H) (pos : Bool)
    (ht : TwistTest y x (Syllable.exponent pos)) :
    TwistRow.Twist y x (if pos then 2 else 3) := by
  have hp : y ^ (if pos then 2 else 3 : ℕ) = y ^ Syllable.exponent pos := by
    cases pos
    · change y ^ 3 = y ^ (-(2 : ℤ))
      rw [zpow_neg, ← show ((2 : ℕ) : ℤ) = 2 by rfl, zpow_natCast]
      apply eq_inv_of_mul_eq_one_left
      rw [←pow_add]
      exact h _
    · exact (zpow_natCast y 2).symm
  unfold TwistRow.Twist
  rw [hp,show cj (cj y x) x = cj y (x ^ 2) by unfold cj; rw [pow_two]; group]
  exact ht

theorem single_edge_iff (h : Five H) (x y : H) (pos : Bool)
    (ht : TwistTest y x (Syllable.exponent pos)) :
    (∀ s ∈ words pos, Commute (FortyTwo.word x y) (checkedWord x y s)) ↔
      Commute (checkedWord x y "XYXYXXyyx") (checkedWord x y "XYXYXXyx") := by
  rw [← test_pair pos h x y ht,(two_edges x y).1]
  exact mark_edge h x y _ (twist_nat h x y pos ht)

theorem one_edge_infinite (h : Five H) (x y : H) (pos : Bool)
    (ht : TwistTest y x (Syllable.exponent pos))
    (fail : ¬ Commute (checkedWord x y "XYXYXXyyx") (checkedWord x y "XYXYXXyx")) :
    ¬ Finite Free.B := by
  intro fin
  have f : Finite (closure ({x,y} : Set H)) := by
    rw [← Free.range_lift h x y]
    exact Finite.of_surjective _ (Free.lift h x y).rangeRestrict_surjective
  exact fail ((two_edges x y).1.mpr ((mark_edge h x y _ (twist_nat h x y pos ht)).mp f))

#print axioms finite_of_mark_edge
#print axioms mark_edge
#print axioms two_edges
#print axioms single_edge_iff
#print axioms one_edge_infinite

end Fifth.Kernel
