import LiteralMagnus
import Degree8
/-! Specialization of the degree-eight test to the exact conjugates of the J₂ grid. -/

namespace LiteralMagnus
open Burnside5.Burnside Burnside5.Burnside.J2Grid
open Free

def ordered (m : Fin 5) : B :=
  let v := J2Orbit.term x y
  v 0 ^ m.val * v 1 ^ m.val * v 2 ^ m.val * v 3 ^ m.val * v 4 ^ m.val

private theorem multiple (n : ℕ) : y^(n%5) = y^n := by
  calc
    _ = y^(n%5 + 5*(n/5)) := by rw [pow_add, pow_mul _ 5, five, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div]

private theorem at_index (i : ℕ) (s : Idx)
    (e : s.val / 5 = i) (f : s.val % 5 = (3*i)%5) :
    cell x y s = J2Orbit.term x y i := by
  simp only [cell, e, f, multiple, J2Orbit.term, pow_mul]

theorem same (m : Fin 5) : ordered m = weightedLine x y 8 m := by
  rw [weightedLine, at_index 0 0 rfl rfl, at_index 1 8 rfl rfl,
    at_index 2 (progression 2 8) rfl rfl, at_index 3 (progression 3 8) rfl rfl,
    at_index 4 (progression 4 8) rfl rfl]
  rfl

theorem original : ordered 1 = J1Half.eval x y ImageComm.J2 := by
  have E : (1 : Fin 5).val = 1 := rfl
  simp only [ordered, E, pow_one, J2Orbit.product x y (five y)]

theorem obstruction (m : Fin 5) (h : ordered m = 1) :
    (3 : ZMod 5) * (m.val : ZMod 5) * ((m.val : ZMod 5) - 1) = 0 := by
  have e : ∀ t : Fin 5, degreeEight 8 t = 3 * (t.val : ZMod 5) * ((t.val : ZMod 5) - 1) :=
    by decide +kernel
  rw [← e]
  exact weighted_necessary 8 m ((same m) ▸ h)

theorem three_exclusions : ordered 2 ≠ 1 ∧ ordered 3 ≠ 1 ∧ ordered 4 ≠ 1 := by
  simp only [same]
  exact other_powers_ne

#print axioms original
#print axioms obstruction
#print axioms three_exclusions
end LiteralMagnus
