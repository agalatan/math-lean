-- codex-2f29
import Petresco
import Eliminate

/-!
For a single generating pair, finitely many fifth-power relations imply every
high Hall–Petresco coefficient in both orientations vanishes. No assumption
of finiteness, nilpotence or bounded exponent on the ambient group is made.
-/

namespace Burnside5.Burnside.Petresco

variable {G : Type*} [Group G]

/-- The ordered correction word at index 12, before exponent reduction. -/
def row12 (a : G) (c : ℕ → G) : G :=
  a^12 * c 2^66 * c 3^220 * c 4^495 * c 5^792 * c 6^924 *
    c 7^792 * c 8^495 * c 9^220 * c 10^66 * c 11^12

set_option maxHeartbeats 1500000 in
theorem explicit_twelve (x y : G) :
    coeff (powers x y) 12 =
      (row12 (x*y) (coeff (powers x y)))⁻¹ * (x^12 * y^12) := by
  let c := coeff (powers x y)
  have e := expand (powers x y) 12
  change terms c 12 13 = x^12 * y^12 at e
  have t : terms c 12 12 =
      1 * c 0^1 * c 1^12 * c 2^66 * c 3^220 * c 4^495 * c 5^792 * c 6^924 *
        c 7^792 * c 8^495 * c 9^220 * c 10^66 * c 11^12 := by rfl
  have h0 : c 0 = 1 := (initial x y).1
  have h1 : c 1 = x*y := (initial x y).2
  rw [terms, Nat.choose_self, pow_one, t, h0, h1, one_pow, one_mul, one_mul] at e
  exact eq_inv_mul_iff_mul_eq.mpr e

theorem swap_twelve (x y : G) :
    coeff (powers y x) 12 =
      (row12 (y*x) (coeff (powers y x)))⁻¹ * (y^12 * x^12) :=
  explicit_twelve y x

private theorem local_mod {g : G} (h : g^5 = 1) (m : ℕ) :
    g ^ m = g ^ (m % 5) := by
  calc
    _ = g ^ (m % 5 + 5 * (m / 5)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add, pow_mul, h, one_pow, mul_one]

/-- With the first five coefficients of fifth power one, a 5-periodic sequence
has all higher coefficients trivial, even if other elements have infinite order. -/
theorem local_high {f c : ℕ → G} (per : ∀ m, f m = f (m % 5))
    (exp : ∀ m, terms c m (m+1) = f m) (small_powers : ∀ i < 5, c i ^ 5 = 1)
    (n : ℕ) (hn : 5 ≤ n) : c n = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have t : terms c n n = terms c (n % 5) n := by
      apply terms_congr
      intro i hi
      by_cases small : i < 5
      · have luc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 5) (n := n) (k := i)
        rw [Nat.mod_eq_of_lt small, Nat.div_eq_of_lt small, Nat.choose_zero_right, mul_one] at luc
        rw [local_mod (small_powers i small) (n.choose i),
          local_mod (small_powers i small) ((n % 5).choose i)]
        exact congrArg (fun j : ℕ ↦ c i ^ j) luc
      · rw [ih i hi (by omega), one_pow, one_pow]
    have e := exp n
    rw [terms, Nat.choose_self, pow_one, t, terms_stable c (show n % 5 + 1 ≤ n by omega),
      exp, per n] at e
    exact mul_left_cancel (e.trans (mul_one _).symm)

private theorem conj_five {u : G} (h : u ^ 5 = 1) (v : G) : (cj u v)^5 = 1 := by
  have E (n : ℕ) : (cj u v)^n = cj (u^n) v := by
    induction n with
    | zero => simp [cj]
    | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [cj]
      group
  rw [E, h]
  simp [cj]

/-- Six particular elements of fifth power one suffice in one ordering. -/
theorem one_order {x y : G} (hx : x^5 = 1) (hy : y^5 = 1) (hxy : (x*y)^5 = 1)
    (hcomm : (cm x y)^5 = 1)
    (h3 : coeff (powers x y) 3 ^ 5 = 1)
    (h4 : coeff (powers x y) 4 ^ 5 = 1)
    (n : ℕ) (hn : 5 ≤ n) : coeff (powers x y) n = 1 := by
  apply local_high (f := powers x y) _ (expand _) _ n hn
  · intro m
    exact congrArg₂ (· * ·) (local_mod hx m) (local_mod hy m)
  · intro i hi
    have d : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases d with rfl | rfl | rfl | rfl | rfl
    · rw [(initial x y).1, one_pow]
    · rw [(initial x y).2, hxy]
    · rw [second]
      exact conj_five hcomm _
    · exact h3
    · exact h4

/-- All indices at least five simultaneously, using eight pair-specific relations. -/
theorem both_orders {x y : G} (hx : x^5 = 1) (hy : y^5 = 1) (hxy : (x*y)^5 = 1)
    (hcomm : (cm x y)^5 = 1)
    (h3 : coeff (powers x y) 3 ^ 5 = 1)
    (h4 : coeff (powers x y) 4 ^ 5 = 1)
    (k3 : coeff (powers y x) 3 ^ 5 = 1)
    (k4 : coeff (powers y x) 4 ^ 5 = 1)
    (n : ℕ) (hn : 5 ≤ n) :
    coeff (powers x y) n = 1 ∧ coeff (powers y x) n = 1 := by
  have hxy' : (y*x)^5 = 1 := by
    rw [show y*x = cj (x*y) x by unfold cj; group]
    exact conj_five hxy _
  have hcomm' : (cm y x)^5 = 1 := by
    rw [show cm y x = (cm x y)⁻¹ by unfold cm cj; group, inv_pow, hcomm, inv_one]
  exact ⟨one_order hx hy hxy hcomm h3 h4 n hn, one_order hy hx hxy' hcomm' k3 k4 n hn⟩

set_option maxHeartbeats 1500000 in
/-- Given only fifth powers of x, y and xy, the three equations
at 5, 6, 7 force all missing fifth powers in that orientation. -/
theorem low_recovery {x y : G} (hx : x^5 = 1) (hy : y^5 = 1) (hxy : (x*y)^5 = 1)
    (hz5 : coeff (powers x y) 5 = 1)
    (hz6 : coeff (powers x y) 6 = 1)
    (hz7 : coeff (powers x y) 7 = 1) :
    coeff (powers x y) 2 ^ 5 = 1 ∧ coeff (powers x y) 3 ^ 5 = 1 ∧
      coeff (powers x y) 4 ^ 5 = 1 := by
  let c := coeff (powers x y)
  have h0 : c 0 = 1 := (initial x y).1
  have h1 : c 1 = x*y := (initial x y).2
  have E5 := expand (powers x y) 5
  have E6 := expand (powers x y) 6
  have E7 := expand (powers x y) 7
  have E2 := expand (powers x y) 2
  change 1 * c 0^1 * c 1^5 * c 2^10 * c 3^10 * c 4^5 * c 5^1 = x^5 * y^5 at E5
  change 1 * c 0^1 * c 1^6 * c 2^15 * c 3^20 * c 4^15 * c 5^6 * c 6^1 = x^6 * y^6 at E6
  change 1 * c 0^1 * c 1^7 * c 2^21 * c 3^35 * c 4^35 * c 5^21 * c 6^7 * c 7^1 =
    x^7 * y^7 at E7
  change 1 * c 0^1 * c 1^2 * c 2^1 = x^2 * y^2 at E2
  change c 5 = 1 at hz5
  change c 6 = 1 at hz6
  change c 7 = 1 at hz7
  simp only [h0,h1,hz5,hz6,hz7,one_pow,pow_one,mul_one,one_mul] at E5 E6 E7 E2
  rw [hx,hy,hxy,one_mul,one_mul] at E5
  rw [local_mod hx 6,local_mod hy 6,local_mod hxy 6,show 6 % 5 = 1 from rfl,
    pow_one,pow_one,pow_one,mul_assoc (x*y),mul_assoc (x*y),mul_eq_left] at E6
  rw [local_mod hx 7,local_mod hy 7,local_mod hxy 7,show 7 % 5 = 2 from rfl,
    ← E2,show c 2^21 = c 2 * c 2^20 from pow_succ' _ 20,
    ← mul_assoc ((x*y)^2) (c 2),mul_assoc ((x*y)^2 * c 2),
    mul_assoc ((x*y)^2 * c 2),mul_eq_left] at E7
  apply eliminate
  · rw [← pow_mul,← pow_mul]
    exact E5
  · rw [← pow_mul,← pow_mul,← pow_mul]
    exact E6
  · rw [← pow_mul,← pow_mul,← pow_mul]
    exact E7

/-- Under just the three triangle relations, no higher ordered coefficient adds
a consequence beyond those at 5, 6 and 7. Apply a second time to the swapped pair. -/
theorem seven_suffices {x y : G} (hx : x^5 = 1) (hy : y^5 = 1) (hxy : (x*y)^5 = 1) :
    (coeff (powers x y) 5 = 1 ∧ coeff (powers x y) 6 = 1 ∧ coeff (powers x y) 7 = 1) ↔
      (∀ n, 5 ≤ n → coeff (powers x y) n = 1) := by
  refine ⟨?_, fun h ↦ ⟨h 5 (by decide), h 6 (by decide), h 7 (by decide)⟩⟩
  rintro ⟨h5,h6,h7⟩
  obtain ⟨h2,h3,h4⟩ := low_recovery hx hy hxy h5 h6 h7
  rw [second] at h2
  have hcomm : (cm x y)^5 = 1 := by
    have q := conj_five h2 y⁻¹
    rw [show cj (cj (cm x y) y) y⁻¹ = cm x y by unfold cj; group] at q
    exact q
  exact one_order hx hy hxy hcomm h3 h4


/-- Both families are equivalent to five additional fifth-power relations
once the three triangle relations hold. -/
theorem both_iff {x y : G} (hx : x^5 = 1) (hy : y^5 = 1) (hxy : (x*y)^5 = 1) :
    (∀ n, 5 ≤ n → coeff (powers x y) n = 1 ∧ coeff (powers y x) n = 1) ↔
      (cm x y)^5 = 1 ∧ coeff (powers x y) 3 ^ 5 = 1 ∧ coeff (powers x y) 4 ^ 5 = 1 ∧
        coeff (powers y x) 3 ^ 5 = 1 ∧ coeff (powers y x) 4 ^ 5 = 1 := by
  constructor
  · intro H
    have hxy' : (y*x)^5 = 1 := by
      rw [show y*x = cj (x*y) x by unfold cj; group]
      exact conj_five hxy _
    obtain ⟨h5,k5⟩ := H 5 (by decide)
    obtain ⟨h6,k6⟩ := H 6 (by decide)
    obtain ⟨h7,k7⟩ := H 7 (by decide)
    obtain ⟨h2,h3,h4⟩ := low_recovery hx hy hxy h5 h6 h7
    obtain ⟨_,k3,k4⟩ := low_recovery hy hx hxy' k5 k6 k7
    rw [second] at h2
    have q := conj_five h2 y⁻¹
    rw [show cj (cj (cm x y) y) y⁻¹ = cm x y by unfold cj; group] at q
    exact ⟨q,h3,h4,k3,k4⟩
  · rintro ⟨hcomm,h3,h4,k3,k4⟩
    exact both_orders hx hy hxy hcomm h3 h4 k3 k4

#print axioms both_iff
#print axioms explicit_twelve
#print axioms swap_twelve
#print axioms local_high
#print axioms one_order
#print axioms both_orders
#print axioms low_recovery
#print axioms seven_suffices

end Burnside5.Burnside.Petresco
