-- Burnside5/Core/Moments.lean
import Burnside5.Core.Charge

namespace Burnside5

namespace Burnside.Moments

abbrev K := Fin 5

/-- The phase contributes its second and third binomial coefficients mod five. -/
def q (a : K) : K := 3*a*(a-1)
def w (a : K) : K := a*(a-1)*(a-2)
def pair (t a b : K) : K × K := (t*(q a-q b), t*(w a-w b))
def row (t a z : K) := pair t a (a-z*t^3)

set_option maxHeartbeats 3000000 in
theorem twoChoices : ∀ t : K, t ≠ 0 →
    t = 1 ∨ t = 2 ∨ -t = 1 ∨ -t = 2 := by decide

set_option maxHeartbeats 3000000 in
theorem recovery : ∀ t a b : K, t ≠ 0 → a - t*(a-b)*t^3 = b := by decide

set_option maxHeartbeats 3000000 in
theorem flip : ∀ t a b : K, (-t)*(b-a) = t*(a-b) ∧ pair (-t) b a = pair t a b :=
  by decide

/-- Every opposite pair with first moment z is represented by
one of the ten rows, with t in {1,2} and a arbitrary. -/
theorem opposite (t a b z : K) (ht : t ≠ 0) (hz : t*(a-b) = z) :
    ∃ u p : K, (u = 1 ∨ u = 2) ∧ pair t a b = row u p z := by
  have h : ∀ u p r : K, u ≠ 0 → u*(p-r) = z → pair u p r = row u p z := by
    intro u p r hu hpr
    unfold row
    rw [← hpr, recovery u p r hu]
  rcases twoChoices t ht with h1 | h2 | h3
  · exact ⟨t, a, Or.inl h1, h t a b ht hz⟩
  · exact ⟨t, a, Or.inr h2, h t a b ht hz⟩
  · exact ⟨-t, b, h3, (flip t a b).2.symm.trans
      (h (-t) b a (neg_ne_zero.mpr ht) ((flip t a b).1.trans hz))⟩

theorem zero (t a b : K) (ht : t ≠ 0) (hz : t*(a-b) = 0) :
    pair t a b = (0,0) := by
  have h := recovery t a b ht
  rw [hz, zero_mul, sub_zero] at h
  subst b
  simp [pair]

end Burnside.Moments

end Burnside5
