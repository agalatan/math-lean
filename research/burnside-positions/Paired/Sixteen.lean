-- codex-2f29, scalar part of the 16-turn calculation
import Mathlib.Tactic.Ring

namespace Paired.Sixteen

def den : ℤ := 72900000000

def c16 (x : ℤ) : ℤ := x^8 - 64*x^7 + 1664*x^6 - 22528*x^5 +
  168960*x^4 - 688128*x^3 + 1376256*x^2 - 1048576*x + 131075

def column (m₀ m₁ m₂ m₃ m₄ m₅ m₆ : ℤ) : ℤ :=
  9555367500000000*m₀ - 72821363175000000*m₁ + 86646401009550000*m₂ -
  33811509332657775*m₃ + 5623641348838631*m₄ - 407261255870000*m₅ + 10524634020000*m₆

/-- Cleared scalar identity at r = 511/100, including both top-degree cancellations. -/
theorem expansion (x : ℤ) :
    den*c16 x + x*(25-x)*(9*100^2*x^2+(6*511-274*100)*100*x+(35*100+511)^2)*
      (900*x^2-5383*x+3000)^2 = column 1 x (x^2) (x^3) (x^4) (x^5) (x^6) := by
  unfold den c16 column
  ring

def value (j : ℤ) : ℤ := column 1 5 45 485 5725 71525 (929805+5*j)

/-- j counts the twelve-turn relations and k the sixteen-turn relations. -/
theorem cutoff (j k : ℤ) (hk : 0 ≤ k) (cases : j ≤ 36 ∨ (j = 48 ∧ 992 ≤ k)) :
    value j < den*(5*k) := by
  unfold value column den
  omega

theorem incompatible (j k : ℤ) (hk : 0 ≤ k) (cases : j ≤ 36 ∨ (j = 48 ∧ 992 ≤ k))
    (positive : den*(5*k) ≤ value j) : False :=
  (not_lt_of_ge positive) (cutoff j k hk cases)

#print axioms expansion
#print axioms incompatible
end Paired.Sixteen
