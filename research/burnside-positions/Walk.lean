-- codex-2f29, arithmetic part of the twelve-syllable spectral test
import Burnside5.Core.Base
import Mathlib.Tactic.Ring

namespace Burnside5.Burnside.Walk

private def column (m n p : ℤ) : ℤ :=
  (35 * 200000 + 1016173)^2 * m +
  (6 * 1016173 - 274 * 200000) * 200000 * n + 9 * 200000^2 * p

private def form (x y z a b c d e : ℤ) : ℤ :=
  x^2 * a + 2*x*y * b + (y^2 + 2*x*z) * c + 2*y*z * d + z^2 * e

/-- Cleared numerator for the listed moment sequence, with denominator 200000².
The input bound on j and the analytic implication are checked separately. -/
def numerator (j : ℤ) : ℤ :=
  form 199 (-332) 56 (column 1 5 45) (column 5 45 485) (column 45 485 5725)
    (column 485 5725 71525) (column 5725 71525 (929805 + 5*j))

theorem endpoint : numerator 48 = -152198867791 := by decide +kernel

theorem affine (j : ℤ) :
    numerator j = numerator 48 + 5644800000000000 * (j - 48) := by
  unfold numerator column form
  ring

theorem negative {j : ℤ} (hj : j ≤ 48) : numerator j < 0 := by
  rw [affine, endpoint]
  omega

theorem incompatible {j : ℤ} (hj : j ≤ 48) (positive : 0 ≤ numerator j) : False :=
  (not_lt_of_ge positive) (negative hj)

end Burnside5.Burnside.Walk
