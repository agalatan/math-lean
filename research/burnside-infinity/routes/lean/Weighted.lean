import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Exact scalar part of the 34-generator Laplacian certificate.
The group counting, orthogonality and spectral arguments are in the note. -/
namespace HWWWeighted

/-- Level n consists of 5 * 4^n words, after removal of a final C syllable. -/
def sq (a b c d e : ℤ) := 5*(a^2 + 4*b^2 + 16*c^2 + 64*d^2 + 256*e^2)

/-- The three scalar inputs for (h, Δh). -/
theorem levels :
    sq 20 11 4 1 0 = 6020 ∧
    sq 36 19 5 1 (-1) = 17300 ∧
    5*(20*36 + 4*11*19 + 16*4*5 + 64*1*1 : ℤ) = 9700 := by
  unfold sq
  norm_num

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem square (d : K) :
    (d-160)*(d-552) = (d-356)^2 - 38416 := by ring

/-- The diagonal coefficient of the 32 other factors is 128.
The 128 off-diagonal translates are orthogonal with the same norm. -/
theorem negative :
    200^2*(17300:ℤ) + 200*(2*128-160-552)*9700 +
    ((128-160)*(128-552)+128)*6020 = -18304*6020 := by norm_num

theorem finite_gap (s : K) (hs : s^2 = 5) : 552 < 200*(5-s) := by
  nlinarith [sq_nonneg (s - 56/25)]

theorem separated (d : K) (h : d ≤ 160 ∨ 552 ≤ d) :
    0 ≤ (d-160)*(d-552) := by
  rcases h with h | h
  · apply mul_nonneg_of_nonpos_of_nonpos <;> linarith
  · apply mul_nonneg <;> linarith

/-- Scalar contradiction for a proposed SOS lower bound with error r. -/
theorem incompatible (r : K) (hr : r < 18304)
    (hp : 0 ≤ 200^2*(17300:K) + 200*(2*128-160-552)*9700 +
      ((128-160)*(128-552)+128)*6020 + r*6020) : False := by
  linarith

#print axioms levels
#print axioms negative
#print axioms square
#print axioms finite_gap
#print axioms separated
#print axioms incompatible
end HWWWeighted
