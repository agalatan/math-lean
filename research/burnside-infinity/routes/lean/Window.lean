import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Exact scalar identities for the weighted 34-generator window.
These lemmas do not assume or prove positivity in the Burnside algebra. -/
namespace HWWWindow
section
variable {R : Type*} [CommRing R]

def g (a : R) := (5*(5-a)-7)*(5*(5-a)-13)

def H (x : R) := 625*x^2 - 11700*x + 46656

theorem reflected (a : R) : g a * g (-a) = H (a^2) := by
  unfold g H
  ring

theorem expanded (x : R) : H x * (2*x-1)^2 =
    2500*x^4 - 49300*x^3 + 234049*x^2 - 198324*x + 46656 := by
  unfold H
  ring

end

theorem moment : (2500:ℤ)*5725 - 49300*485 + 234049*45 - 198324*5 + 46656 = -10759 := by
  norm_num

theorem negative : (2500:ℤ)*5725 - 49300*485 + 234049*45 - 198324*5 + 46656 < 0 := by
  rw [moment]
  norm_num

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem weighted (d e : K) (lo : 7 < 5*d) (hi : 5*d < 13)
    (left : 0 ≤ e) (right : e ≤ 160) :
    (1000*d+e-1400)*(1000*d+e-2760) < 0 := by
  apply mul_neg_of_pos_of_neg <;> linarith

theorem outside (d e : K) (h : d = 0 ∨ 2760 < 1000*d)
    (left : 0 ≤ e) (right : e ≤ 160) :
    0 < (1000*d+e-1400)*(1000*d+e-2760) := by
  rcases h with h | h
  · apply mul_pos_of_neg_of_neg <;> linarith
  · apply mul_pos <;> linarith

theorem finite_gap (s : K) (hs : s^2 = 5) : 2760 < 1000*(5-s) := by
  nlinarith [sq_nonneg (s - 56/25)]

#print axioms reflected
#print axioms expanded
#print axioms negative
#print axioms weighted
#print axioms outside
#print axioms finite_gap
end HWWWindow
