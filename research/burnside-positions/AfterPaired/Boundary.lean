import Mathlib.Tactic.Ring

/-!
# Scalar walk certificate at 5.110172

codex-2f29. The expansion holds in any commutative ring. The final inequality
takes the walk moments and the combinatorial case split as inputs.
-/

namespace Paired.Boundary

section Identity

variable {R : Type*} [CommRing R]

/-- Common denominator for the multiplier, the quadratic test and the square. -/
def den : R := 72900000000000000000000000000000

theorem denominator : (den : R) = 9 * 100000 * 1000000^2 * 9000000^2 := by
  unfold den
  ring

/-- Polynomial counting sixteen-turn cyclically reduced walks. -/
def c16 (x : R) : R := x^8 - 64*x^7 + 1664*x^6 - 22528*x^5 +
  168960*x^4 - 688128*x^3 + 1376256*x^2 - 1048576*x + 131075

/-- Linear form applied to powers in the identity and to moments in the cutoff. -/
def column (m₀ m₁ m₂ m₃ m₄ m₅ m₆ : R) : R :=
  10646658571624866916229800892700000000*m₀ - 75528153967989114558334183009820400000*m₁ +
  88544431447627038438492770252677033200*m₂ - 34292110942724954520204387521988501488*m₃ +
  5675364558496913810791689907897600000*m₄ - 409688985789946945412507000000000000*m₅ +
  10565158331916420300000000000000000*m₆

/-- Clearing denominators at r = 5110172/1000000 and t = 23487/100000
cancels the seventh and eighth powers of x. -/
theorem expansion (x : R) :
    den*c16 x + (25-x)*(100000*x+23487)*
      (9*1000000^2*x^2+(6*5110172-274*1000000)*1000000*x+(35*1000000+5110172)^2)*
      (9000000*x^2-54887431*x+33988500)^2 = column 1 x (x^2) (x^3) (x^4) (x^5) (x^6) := by
  unfold den c16 column
  ring

end Identity

/-- The expected value of the cleared polynomial at the prescribed moments. -/
def value (j : ℤ) : ℤ := column 1 5 45 485 5725 71525 (929805+5*j)

/-- Here j counts twelve-turn relations and k counts sixteen-turn relations. -/
theorem cutoff (j k : ℤ) (hk : 0 ≤ k) (cases : j ≤ 36 ∨ (j = 48 ∧ 992 ≤ k)) :
    value j < den*(5*k) := by
  unfold value column den
  omega

/-- The lower bound from operator positivity contradicts the two possible cases. -/
theorem incompatible (j k : ℤ) (hk : 0 ≤ k) (cases : j ≤ 36 ∨ (j = 48 ∧ 992 ≤ k))
    (positive : den*(5*k) ≤ value j) : False :=
  (not_lt_of_ge positive) (cutoff j k hk cases)

#print axioms denominator
#print axioms expansion
#print axioms cutoff
#print axioms incompatible

end Paired.Boundary
