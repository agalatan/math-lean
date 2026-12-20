-- codex-2f29. The ordered Hall–Petresco coefficients for a prime-periodic sequence.
import Burnside5.Core.Free
import Mathlib.Tactic.Group
import Mathlib.Data.Nat.Choose.Lucas

/-!
For a sequence f the convention is f(m) = c₀ c₁^m c₂^(m choose 2) ... cₘ.
The factors are ordered by increasing index. For f(m) = x^m y^m we have c₀ = 1
and c₁ = xy. No assertion about membership in a central series is required.
-/

namespace Burnside5.Burnside.Petresco

variable {G : Type*} [Group G]

/-- The ordered product of terms of indices strictly below n. -/
def terms (c : ℕ → G) (m : ℕ) : ℕ → G
  | 0 => 1
  | i + 1 => terms c m i * c i ^ m.choose i

/-- The coefficient of index m is the unique last factor at time m. -/
def coeff (f : ℕ → G) (m : ℕ) : G :=
  (terms (fun i ↦ if _ : i < m then coeff f i else 1) m m)⁻¹ * f m
termination_by m

theorem terms_congr {c d : ℕ → G} {m n j : ℕ}
    (h : ∀ i < j, c i ^ m.choose i = d i ^ n.choose i) :
    terms c m j = terms d n j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [terms, terms, h j (Nat.lt_succ_self j), ih (fun i hi ↦ h i (by omega))]

theorem expand (f : ℕ → G) (m : ℕ) : terms (coeff f) m (m+1) = f m := by
  have t : terms (coeff f) m m =
      terms (fun i ↦ if _ : i < m then coeff f i else 1) m m := by
    apply terms_congr
    intro i hi
    simp [hi]
  rw [terms, Nat.choose_self, pow_one, coeff, t, mul_inv_cancel_left]

theorem unique {f c : ℕ → G} (h : ∀ m, terms c m (m+1) = f m) : c = coeff f := by
  funext m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have t : terms c m m = terms (coeff f) m m := by
      exact terms_congr (fun i hi ↦ by rw [ih i hi])
    have e := (h m).trans (expand f m).symm
    rw [terms, terms, Nat.choose_self, pow_one, pow_one, t] at e
    exact mul_left_cancel e

theorem terms_stable (c : ℕ → G) {m n : ℕ} (h : m + 1 ≤ n) :
    terms c m n = terms c m (m+1) := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [terms, Nat.choose_eq_zero_of_lt hn, pow_zero, mul_one, ih]

variable {p : ℕ}

theorem powers_mod (law : ∀ g : G, g ^ p = 1) (g : G) (n : ℕ) :
    g ^ n = g ^ (n % p) := by
  calc
    _ = g ^ (n % p + p * (n / p)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add, pow_mul, law, one_pow, mul_one]

/-- Prime-periodic sequences in groups of exponent dividing p have no coefficients
of index p or higher. This is valid for noncommutative groups. -/
theorem high [Fact p.Prime] (law : ∀ g : G, g ^ p = 1) {f c : ℕ → G}
    (per : ∀ m, f m = f (m % p)) (exp : ∀ m, terms c m (m+1) = f m)
    (n : ℕ) (hn : p ≤ n) : c n = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have t : terms c n n = terms c (n % p) n := by
      apply terms_congr
      intro i hi
      by_cases small : i < p
      · have luc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := n) (k := i)
        rw [Nat.mod_eq_of_lt small, Nat.div_eq_of_lt small, Nat.choose_zero_right, mul_one] at luc
        rw [powers_mod law (c i) (n.choose i), powers_mod law (c i) ((n % p).choose i)]
        exact congrArg (fun j : ℕ ↦ c i ^ j) luc
      · rw [ih i hi (by omega), one_pow, one_pow]
    have lt := Nat.mod_lt n (Fact.out : p.Prime).pos
    have e := exp n
    rw [terms, Nat.choose_self, pow_one, t, terms_stable c (show n % p + 1 ≤ n by omega),
      exp, per n] at e
    exact mul_left_cancel (e.trans (mul_one _).symm)

def powers (x y : G) (m : ℕ) := x ^ m * y ^ m

theorem initial (x y : G) : coeff (powers x y) 0 = 1 ∧ coeff (powers x y) 1 = x*y := by
  have h := expand (powers x y) 0
  have h' := expand (powers x y) 1
  simp [terms,powers] at h
  simp [terms,h,powers] at h'
  exact ⟨h,h'⟩

theorem second (x y : G) : coeff (powers x y) 2 = cj (cm x y) y := by
  have eq := expand (powers x y) 2
  obtain ⟨h0,h1⟩ := initial x y
  simp only [terms, h0, h1, Nat.choose_one_right, Nat.choose_self, pow_one, one_pow, one_mul,
    powers] at eq
  rw [eq_inv_mul_iff_mul_eq.mpr eq, pow_two (x*y), pow_two x, pow_two y]
  unfold cm cj
  group

theorem five (law : Five G) (x y : G) (n : ℕ) (hn : 5 ≤ n) :
    coeff (powers x y) n = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply high (p := 5) law _ (expand (powers x y)) n hn
  intro m
  exact congrArg₂ (· * ·) (powers_mod law x m) (powers_mod law y m)

theorem twelve : coeff (powers Free.x Free.y) 12 = 1 :=
  five Free.five _ _ 12 (by decide)

#print axioms expand
#print axioms unique
#print axioms high
#print axioms initial
#print axioms second
#print axioms five
#print axioms twelve
end Burnside5.Burnside.Petresco
