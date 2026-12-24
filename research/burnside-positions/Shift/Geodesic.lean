import Mathlib.Tactic.NormNum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar inequalities for the Shift graph

codex-1e9f, issue 65. The band factorization, walk counts and operator
interpretations are inputs to these calculations.
-/

namespace Shift.Geodesic

/-- An edge in the scalar inequality for a column of a band factor. -/
theorem weightedEdge (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b) :
    2*x*y ≤ b/a*x^2 + a/b*y^2 := by
  field_simp
  nlinarith only [sq_nonneg (b*x - a*y)]

/-- The nonconstant cyclic shifts of the zero-sum vector used on a five-star. -/
def star {R : Type*} [CommRing R] (k x y : R) : R :=
  (1000^2+2*309^2+2*809^2)*k +
  2*(2*1000*309-2*309*809+809^2)*x +
  2*(309^2-2*1000*809-2*309*809)*y

/-- The five-star estimate with either choice of the extremal turn. -/
theorem fiveStar (k x y c : ℝ) (h : x ≤ c*k) (hy : 0 ≤ star k x y) :
    2022481*(5*k+10*(x+y)) ≤ (25*2022481-27950000*(1-c))*k := by
  unfold star at hy
  linarith only [h, hy]

/-- At band seven the rational path estimate suffices with room to spare. -/
theorem bandSeven (k x y : ℝ) (hk : 0 ≤ k) (h : x ≤ 939693/1000000*k)
    (hy : 0 ≤ star k x y) : 5000*(5*k+10*(x+y)) ≤ 120833*k := by
  linarith only [hk, fiveStar k x y _ h hy]

/-- At band six we use the slightly weaker rational bound 23.95. -/
theorem bandSix (k x y : ℝ) (hk : 0 ≤ k) (h : x ≤ 923880/1000000*k)
    (hy : 0 ≤ star k x y) : 20*(5*k+10*(x+y)) ≤ 479*k := by
  linarith only [hk, fiveStar k x y _ h hy]

/-- The path inequality for a factor column with support in 7 consecutive positions. -/
theorem path7 (a b c d e f g : ℝ) :
    a*b + b*c + c*d + d*e + e*f + f*g ≤
      923880/1000000 * (a^2 + b^2 + c^2 + d^2 + e^2 + f^2 + g^2) := by
  linarith only [
    weightedEdge 38268343 70710678 a b (by norm_num) (by norm_num),
    weightedEdge 70710678 92387953 b c (by norm_num) (by norm_num),
    weightedEdge 92387953 100000000 c d (by norm_num) (by norm_num),
    weightedEdge 100000000 92387953 d e (by norm_num) (by norm_num),
    weightedEdge 92387953 70710678 e f (by norm_num) (by norm_num),
    weightedEdge 70710678 38268343 f g (by norm_num) (by norm_num),
    sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d,
    sq_nonneg e, sq_nonneg f, sq_nonneg g]

/-- The path inequality for a factor column with support in 8 consecutive positions. -/
theorem path8 (a b c d e f g h : ℝ) :
    a*b + b*c + c*d + d*e + e*f + f*g + g*h ≤
      939693/1000000 * (a^2 + b^2 + c^2 + d^2 + e^2 + f^2 + g^2 + h^2) := by
  linarith only [
    weightedEdge 34202014 64278761 a b (by norm_num) (by norm_num),
    weightedEdge 64278761 86602540 b c (by norm_num) (by norm_num),
    weightedEdge 86602540 98480775 c d (by norm_num) (by norm_num),
    weightedEdge 98480775 98480775 d e (by norm_num) (by norm_num),
    weightedEdge 98480775 86602540 e f (by norm_num) (by norm_num),
    weightedEdge 86602540 64278761 f g (by norm_num) (by norm_num),
    weightedEdge 64278761 34202014 g h (by norm_num) (by norm_num),
    sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d,
    sq_nonneg e, sq_nonneg f, sq_nonneg g, sq_nonneg h]

section Polynomial

variable {R : Type*} [CommRing R]

/-- Cyclically reduced walk polynomial from the sixteen-turn count. -/
def c16 (x : R) : R := x^8 - 64*x^7 + 1664*x^6 - 22528*x^5 +
  168960*x^4 - 688128*x^3 + 1376256*x^2 - 1048576*x + 131075

/-- Denominator from the geodesic bound, spectral factor and squared test. -/
def lDen : R := 9 * 5000 * 1000000^2 * 562500^2

/-- Linear form for the cleared L polynomial. -/
def lCol (m₀ m₁ m₂ m₃ m₄ m₅ m₆ : R) : R :=
  1866282714843750000000000000000000*m₀ -
  13491211717089411643434371740470000*m₁ +
  15510223531297935561776130995047200*m₂ -
  5932227969156471979854679302051568*m₃ +
  972836129359333438360312676480000*m₄ -
  69789281809995948865187500000000*m₅ +
  1792519989788145937500000000000*m₆

/-- The terms of degrees eight and seven cancel at r = 5.116284. -/
theorem lExpansion (x : R) :
    lDen*c16 x + (120833-5000*x)*x*
      (9*1000000^2*x^2+(6*5116284-274*1000000)*1000000*x+(35*1000000+5116284)^2)*
      (562500*x^2-3599947*x+2720025)^2 = lCol 1 x (x^2) (x^3) (x^4) (x^5) (x^6) := by
  unfold lDen c16 lCol
  ring

/-- Linear form for the cleared W polynomial. -/
def wCol (m₀ m₁ m₂ m₃ m₄ m₅ m₆ : R) : R :=
  1806106293565964*m₀ -
  5490579327259468*m₁ +
  5085918035285979*m₂ -
  1418374984230500*m₃ +
  162089925366000*m₄ -
  8147360000000*m₅ +
  150000000000*m₆

/-- The positive multiplier for W at s = 69.278, scaled by 500 times 5000 squared. -/
theorem wExpansion (x : R) :
    (6000*x^2-108500*x+427139)*(5000*x^2-90581*x+65026)^2 =
      wCol 1 x (x^2) (x^3) (x^4) (x^5) (x^6) := by
  unfold wCol
  ring

end Polynomial

/-- Scalar contradiction for L given the case split and the band estimate. -/
theorem lCutoff (j k : ℤ) (hk : 0 ≤ k) (cases : j ≤ 24 ∨ (j = 36 ∧ 912 ≤ k)) :
    lCol 1 5 45 485 5725 71525 (929805+5*j) < lDen*(5*k) := by
  unfold lCol lDen
  omega

/-- The inner ball can incur a deficit of at most 36 at each even vertex. -/
theorem innerBall (x : ℝ) : 12*x - 36 ≤ x^2 := by
  nlinarith only [sq_nonneg (x-6)]

/-- On the outer sphere an entry is twelve times a walk count. -/
theorem outerSphere (n : ℕ) : 12*(12*(n : ℝ)) ≤ (12*(n : ℝ))^2 := by
  by_cases h : n = 0
  · simp [h]
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  nlinarith

/-- The two band inequalities give an upper bound on the squared column norm. -/
theorem wUpper (a b c : ℝ) (ab : 20*b ≤ 479*a) (bc : 5000*c ≤ 120833*b) :
    12*c - 217*b + 427139/500*a ≤ 65065221/25000*a := by
  linarith only [ab, bc]

/-- The lower bound from the column sum, with denominators cleared. -/
theorem wLower :
    12*((6000*25^2-108500*25+427139 : ℤ)*(5000*25^2-90581*25+65026)) -
      36*5461*(500*5000) = 4*3943702077417 := by
  norm_num

/-- At every allowed twelve-turn count the upper bound is strictly too small. -/
theorem wCutoff (j : ℤ) (hj : j ≤ 36) :
    625000*65065221*wCol 1 5 45 485 5725 71525 (929805+5*j) <
      3943702077417*25000*(500*5000^2) := by
  unfold wCol
  omega

#print axioms path7
#print axioms path8
#print axioms bandSix
#print axioms bandSeven
#print axioms lExpansion
#print axioms lCutoff
#print axioms wExpansion
#print axioms innerBall
#print axioms outerSphere
#print axioms wUpper
#print axioms wLower
#print axioms wCutoff

end Shift.Geodesic
