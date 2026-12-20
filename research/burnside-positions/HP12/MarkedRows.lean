-- codex-2f29
import Petresco

namespace Burnside5.Burnside.Marked
open Petresco
variable {G : Type*} [Group G]

def rows (x y a b c : G) : Prop :=
  x ^ 5 = 1 ∧ y ^ 5 = 1 ∧ (x*y) ^ 5 = 1 ∧
  a ^ 5 = 1 ∧ b ^ 5 = 1 ∧ c ^ 5 = 1 ∧
  (x*y)^2 * a = x^2 * y^2 ∧
  (x*y)^3 * a^3 * b = x^3 * y^3 ∧
  (x*y)^4 * a^6 * b^4 * c = x^4 * y^4

/-- Only marked fifth powers are assumed. -/
def Laws (x y : G) : Prop :=
  x ^ 5 = 1 ∧ y ^ 5 = 1 ∧
  (∀ i, i < 5 → coeff (powers x y) i ^ 5 = 1) ∧
  (∀ i, 5 ≤ i → coeff (powers x y) i = 1)

private theorem mod5 {a : G} (h : a^5 = 1) (n : ℕ) : a^n = a^(n%5) := by
  calc
    _ = a^(n%5 + 5*(n/5)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add,pow_mul,h,one_pow,mul_one]

private theorem marked_high {x y : G} (hx : x^5 = 1) (hy : y^5 = 1)
    (low : ∀ i, i < 5 → coeff (powers x y) i ^ 5 = 1)
    (n : ℕ) (hn : 5 ≤ n) : coeff (powers x y) n = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let c := coeff (powers x y)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have t : terms c n n = terms c (n % 5) n := by
      apply terms_congr
      intro i hi
      change coeff (powers x y) i ^ _ = coeff (powers x y) i ^ _
      by_cases small : i < 5
      · have luc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 5) (n := n) (k := i)
        rw [Nat.mod_eq_of_lt small,Nat.div_eq_of_lt small,Nat.choose_zero_right,mul_one] at luc
        rw [mod5 (low i small) (n.choose i),mod5 (low i small) ((n % 5).choose i)]
        exact congrArg (fun j : ℕ ↦ c i ^ j) luc
      · rw [ih i hi (by omega),one_pow,one_pow]
    have per : powers x y n = powers x y (n%5) :=
      congrArg₂ (· * ·) (mod5 hx n) (mod5 hy n)
    have e := expand (powers x y) n
    rw [terms, Nat.choose_self, pow_one, t, terms_stable c (show n % 5 + 1 ≤ n by omega),
      expand, per] at e
    exact mul_left_cancel (e.trans (mul_one _).symm)

theorem rows_laws {x y a b c : G} (h : rows x y a b c) : Laws x y := by
  obtain ⟨hx,hy,hxy,ha,hb,hc,e2,e3,e4⟩ := h
  obtain ⟨h0,h1⟩ := initial x y
  have f2 := expand (powers x y) 2
  have f3 := expand (powers x y) 3
  have f4 := expand (powers x y) 4
  simp only [terms,h0,h1,one_pow,one_mul] at f2 f3 f4
  change (x*y)^2 * coeff (powers x y) 2 ^ 1 = x^2*y^2 at f2
  rw [pow_one] at f2
  have a2 := mul_left_cancel (f2.trans e2.symm)
  rw [a2] at f3 f4
  change (x*y)^3 * a^3 * coeff (powers x y) 3 ^ 1 = x^3*y^3 at f3
  rw [pow_one] at f3
  have b3 := mul_left_cancel (f3.trans e3.symm)
  rw [b3] at f4
  change (x*y)^4 * a^6 * b^4 * coeff (powers x y) 4 ^ 1 = x^4*y^4 at f4
  rw [pow_one] at f4
  have c4 := mul_left_cancel (f4.trans e4.symm)
  have low : ∀ i, i < 5 → coeff (powers x y) i ^ 5 = 1 := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl
    · rw [h0,one_pow]
    · rw [h1,hxy]
    · rw [a2,ha]
    · rw [b3,hb]
    · rw [c4,hc]
  exact ⟨hx,hy,low,marked_high hx hy low⟩

#print axioms rows_laws
end Burnside5.Burnside.Marked
