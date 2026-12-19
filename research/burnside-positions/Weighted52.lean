import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.ZMod.Basic

/-!
Weight obstruction for fifth-power insertions in a two-letter Magnus expansion.
Agent codex-2f29.  The alphabet is X = false, Y = true. In characteristic five
each inverse letter can be replaced by 24 positive copies below weight 25.
-/
namespace Weighted52
open scoped Pointwise Classical

abbrev Word := FreeMonoid Bool
abbrev R := MonoidAlgebra (ZMod 5) Word

local instance : CharP R 5 where
  cast_eq_zero_iff n := by
    rw [MonoidAlgebra.natCast_def, MonoidAlgebra.single_eq_zero]
    exact CharP.cast_eq_zero_iff (ZMod 5) 5 n

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def wt (w : Word) : ℕ := w.toList.count false + 5 * w.toList.count true

def High (n : ℕ) (f : R) : Prop := ∀ w, wt w < n → f.coeff w = 0

variable {a b c d : R} {n m : ℕ}

theorem High.mul (ha : High n a) (hb : High m b) : High (n + m) (a * b) := by
  intro w hw
  by_contra hn
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.mp
    (MonoidAlgebra.support_coeff_mul_subset a b (Finsupp.mem_support_iff.mpr hn))
  have h₁ : n ≤ wt u := le_of_not_gt fun h => Finsupp.mem_support_iff.mp hu (ha u h)
  have h₂ : m ≤ wt v := le_of_not_gt fun h => Finsupp.mem_support_iff.mp hv (hb v h)
  simp only [wt, FreeMonoid.toList_mul, List.count_append] at h₁ h₂ hw
  omega

theorem High.add (ha : High n a) (hb : High n b) : High n (a + b) := by
  intro w hw
  simp [ha w hw, hb w hw]

theorem high_zero (n : ℕ) : High n 0 := by
  intro w _
  simp

theorem high_any (a : R) : High 0 a := fun _ h => (Nat.not_lt_zero _ h).elim

theorem High.sandwich (h : High n a) (l r : R) : High n (l * a * r) := by
  simpa using ((high_any l).mul h).mul (high_any r)

theorem High.trans (ha : High n (a-b)) (hb : High n (b-c)) : High n (a-c) := by
  simpa only [sub_add_sub_cancel] using ha.add hb

theorem High.congr_mul (ha : High n (a-b)) (hb : High n (c-d)) :
    High n (a*c-b*d) := by
  have h₁ := ha.sandwich 1 c
  have h₂ := hb.sandwich b 1
  simp only [one_mul, sub_mul, mul_one, mul_sub] at h₁ h₂
  exact h₁.trans h₂

theorem High.congr_pow (ha : High n (a-b)) (k : ℕ) : High n (a^k-b^k) := by
  induction k with
  | zero => simpa using high_zero n
  | succ k h =>
    rw [pow_succ, pow_succ]
    exact h.congr_mul ha

theorem High.fifth (ha : High n (a-1)) : High (n*5) (a^5-1) := by
  have h := (((ha.mul ha).mul ha).mul ha).mul ha
  change High (n+n+n+n+n) ((a-1)*(a-1)*(a-1)*(a-1)*(a-1)) at h
  rw [show n*5 = n+n+n+n+n by omega, ← one_pow 5 (M := R), ← sub_pow_char_of_commute 5 (Commute.one_right a)]
  simpa only [pow_succ, pow_zero, one_mul] using h

noncomputable def letter (b : Bool) : R := 1 + MonoidAlgebra.single (FreeMonoid.of b) 1

theorem letter_high (b : Bool) : High (if b then 5 else 1) (letter b - 1) := by
  intro w hw
  rw [letter, add_sub_cancel_left, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split
  · subst w
    cases b <;> simp [wt] at hw
  · rfl

theorem period (b : Bool) : High 25 ((letter b)^25 - 1) := by
  have he : High 1 (letter b - 1) := by
    intro w hw
    exact letter_high b w (by split <;> omega)
  rw [show (25 : ℕ) = 5 * 5 from rfl, pow_mul]
  exact he.fifth.fifth

noncomputable def expansion (l : List Bool) : R := (l.map letter).prod

theorem horizontal (l : List Bool) : High 5 (expansion l - letter false ^ l.count false) := by
  induction l with
  | nil => simp [expansion, high_zero]
  | cons b l ih =>
    change High 5 (letter b * expansion l - _)
    cases b with
    | false =>
      simp only [List.count_cons_self, pow_succ']
      exact (show High 5 (letter false - letter false) by rw [sub_self]; exact high_zero 5).congr_mul ih
    | true =>
      simpa using (show High 5 (letter true - 1) from letter_high true).congr_mul ih

theorem vertical (l : List Bool) (hl : 5 ∣ l.count false) : High 25 (expansion l ^ 5 - 1) := by
  obtain ⟨k, hk⟩ := hl
  have h := horizontal l
  rw [hk, pow_mul] at h
  have j := (show High 1 (letter false - 1) from letter_high false).fifth.congr_pow k
  rw [one_pow] at j
  exact (h.trans j).fifth

theorem insertion (l : List Bool) (hl : 5 ∣ l.count false) (L S : R)
    (w : Word) (hw : wt w < 25) :
    (L * expansion l ^ 5 * S).coeff w = (L * S).coeff w := by
  have h := (vertical l hl).sandwich L S w hw
  rw [mul_sub, mul_one, sub_mul, MonoidAlgebra.coeff_sub, Finsupp.sub_apply] at h
  exact sub_eq_zero.mp h

/-- The two modular discrepancies of the ordered products in PR 116. -/
theorem witnesses (l : List Bool) (hl : 5 ∣ l.count false) (L S : R) :
    let X := FreeMonoid.of false
    let Y := FreeMonoid.of true
    let P := L * expansion l ^ 5 * S
    P.coeff (X^11 * Y) = (L*S).coeff (X^11 * Y) ∧
    P.coeff (X^10 * Y^2) = (L*S).coeff (X^10 * Y^2) := by
  exact ⟨insertion l hl L S _ (by decide), insertion l hl L S _ (by decide)⟩

#print axioms witnesses
#print axioms period
#print axioms insertion
end Weighted52
