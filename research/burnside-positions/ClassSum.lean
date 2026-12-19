-- codex-2f29. Cyclic coefficient sums on the ordinary group algebra.
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NoncommRing

namespace Burnside5.Burnside.ClassSum

abbrev k := ZMod 5
variable {R : Type*} [Ring R]

private def orbit (a b c d e : R) : R :=
  a*b*c*d*e + b*c*d*e*a + c*d*e*a*b + d*e*a*b*c + e*a*b*c*d

private theorem cycle (f : R →+ k) (h : ∀ a b, f (a*b) = f (b*a)) (a b c d e : R) :
    f (orbit a b c d e) = 0 := by
  have rot (u v w x y : R) : f (u*v*w*x*y) = f (v*w*x*y*u) := by
    simpa only [mul_assoc] using h u (v*w*x*y)
  unfold orbit
  simp only [map_add]
  rw [rot a b c d e, rot b c d e a, rot c d e a b, rot d e a b c]
  exact (show ∀ x : k, x+x+x+x+x = 0 by decide +kernel) _

set_option maxHeartbeats 800000 in
theorem cyclic_fifth (f : R →+ k) (h : ∀ a b, f (a*b) = f (b*a)) (a b : R) :
    f ((a+b)^5) = f (a^5) + f (b^5) := by
  have eq : (a+b)^5 = a^5 + b^5 + orbit a a a a b + orbit a a a b b +
      orbit a a b a b + orbit b b b a a + orbit b b a b a + orbit b b b b a := by
    unfold orbit
    noncomm_ring
  rw [eq]
  simp only [map_add, cycle f h, add_zero]

variable {G : Type*} [Group G]
abbrev A (G : Type*) [Group G] := MonoidAlgebra k G

def test (p : G → k) : A G →+ k where
  toFun x := x.coeff.sum fun g c => c * p g
  map_zero' := by simp
  map_add' x y := by
    rw [MonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

private theorem test_single (p : G → k) (g : G) (r : k) :
    test p (MonoidAlgebra.single g r) = r * p g := by
  change (MonoidAlgebra.single g r).coeff.sum (fun g c => c * p g) = _
  rw [MonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (zero_mul _)

theorem cyclic (p : G → k) (h : ∀ a b, p (a*b) = p (b*a)) (x y : A G) :
    test p (x*y) = test p (y*x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x z ih iz => rw [add_mul,mul_add,map_add,map_add,ih,iz]
  | single a r =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add z w iz iw => rw [add_mul,mul_add,map_add,map_add,iz,iw]
    | single b s =>
      rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, test_single,
        test_single, h a b, mul_comm r s]

def aug : A G →+ k := test (fun _ => 1)

theorem fifth (five : ∀ g : G, g ^ 5 = 1) (p : G → k)
    (h : ∀ a b, p (a*b) = p (b*a)) (x : A G) :
    test p (x^5) = aug x * p 1 := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y ix iy => rw [cyclic_fifth _ (cyclic p h), map_add, add_mul, ix, iy]
  | single g r =>
    rw [MonoidAlgebra.single_pow, five, test_single, aug, test_single, mul_one]
    rw [(show ∀ i : k, i ^ 5 = i by decide +kernel) r]

theorem aug_mul (x y : A G) : aug (x*y) = aug x * aug y := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x z ih iz => rw [add_mul,map_add,map_add,add_mul,ih,iz]
  | single a r =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add z w iz iw => rw [mul_add,map_add,map_add,mul_add,iz,iw]
    | single b s =>
      simp only [MonoidAlgebra.single_mul_single, aug, test_single, mul_one]

open scoped Classical in
noncomputable def indicator (g u : G) : k := if IsConj g u then 1 else 0

/-- All positive powers of d=e^5 have sum zero in each conjugacy class. -/
theorem all_powers (five : ∀ g : G, g ^ 5 = 1) (e : A G) (zero : aug e = 0)
    (g : G) (n : ℕ) : test (indicator g) ((e^5)^(n+1)) = 0 := by
  have h (a b : G) : indicator g (a*b) = indicator g (b*a) := by
    have q : IsConj (a*b) (b*a) :=
      isConj_iff.mpr ⟨b, by simp only [mul_assoc, mul_inv_cancel, mul_one]⟩
    have eq : IsConj g (a*b) ↔ IsConj g (b*a) :=
      ⟨fun p => p.trans q, fun p => p.trans q.symm⟩
    unfold indicator
    by_cases c : IsConj g (a*b)
    · exact (ite_eq_left c).trans (ite_eq_left (eq.mp c)).symm
    · exact (ite_eq_right c).trans (ite_eq_right (mt eq.mpr c)).symm
  rw [← pow_mul, Nat.mul_comm, pow_mul, fifth five _ h, pow_succ, aug_mul, zero,
    mul_zero, zero_mul]

end Burnside5.Burnside.ClassSum
