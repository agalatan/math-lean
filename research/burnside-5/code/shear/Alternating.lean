-- codex-8e3d, #131
import Mathlib.Tactic.Group
import Mathlib.Algebra.Group.Commute.Basic

/-!
The change of generators used in the alternating test. No hypothesis
of finiteness is made in this calculation.
-/
namespace BurnsideAlternating

variable {G : Type*} [Group G]

def cj (a b : G) := b⁻¹ * a * b
def cm (a b : G) := a⁻¹ * cj a b
def defect (m n : G) := cm (cm m (cj m n)) n

theorem translate (m n : G) :
    (cm m (cj m n))⁻¹ =
      n⁻¹ * ((cj n (n*m))^2 * (cj n ((n*m)^2))⁻¹) := by
  simp only [cm, cj, pow_two]
  group

theorem weighted (five : ∀ a : G, a^5 = 1) (m n : G) :
    defect m n = 1 ↔ Commute n ((cj n ((n*m)^1))^2 * (cj n ((n*m)^2))^4) := by
  have fourth (a : G) : a^4 = a⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, five]
  rw [pow_one, fourth]
  have e : ∀ u : G, cm u n = 1 ↔ Commute n u⁻¹ := by
    intro u
    rw [cm, cj, inv_mul_eq_one, mul_assoc, eq_comm (a := u), inv_mul_eq_iff_eq_mul]
    constructor
    · intro h
      exact (show Commute u n from h).symm.inv_right
    · intro h
      simpa using h.inv_right.symm.eq
  rw [defect, e, translate]
  constructor
  · intro h
    simpa using (Commute.refl n).mul_right h
  · intro h
    exact (Commute.refl n).inv_right.mul_right h

theorem recover (m n : G) : n⁻¹ * (n * m) = m := by group

#print axioms translate
#print axioms weighted
#print axioms recover

end BurnsideAlternating
