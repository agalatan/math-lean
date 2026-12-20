import IntegralWalk
import Mathlib.Tactic.NoncommRing
import Mathlib.RingTheory.Algebraic.Basic
open MonoidAlgebra
namespace IntegralWalk
noncomputable section
variable {G : Type*} [Group G]
theorem norm_sq (a : G) (a5 : a^5 = 1) : norm a * norm a = 5 * norm a := by
  let z := of ℤ G a
  have shift : norm a * z = norm a := by
    have eq : z ^ 5 = 1 := by rw [show z = of ℤ G a from rfl, ← map_pow, a5, map_one]
    have form : norm a = 1 + z + z^2 + z^3 + z^4 := by
      unfold norm
      rw [← Finset.sum_range (fun i => of ℤ G (a^i))]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, map_pow,
        pow_zero, pow_one, z]
    rw [form]
    simp only [add_mul, one_mul, ← pow_succ, ← sq, eq]
    noncomm_ring
  have allPow (n : ℕ) : norm a * z^n = norm a := by
    induction n with
    | zero => rw [pow_zero,mul_one]
    | succ n ih => rw [pow_succ,← mul_assoc, ih,shift]
  conv_lhs => rhs; unfold norm
  rw [Finset.mul_sum]
  simp only [map_pow, show of ℤ G a = z from rfl, allPow, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  noncomm_ring

variable {R : Type*} [Ring R]
def X (p q : R) := p*q*(5-p)
def Y (p q : R) := (5-p)*q*p

theorem identities (p q : R) (hp : p*p = 5*p) (hq : q*q = 5*q) :
    X p q * X p q = 0 ∧ Y p q * Y p q = 0 ∧
    X p q * Y p q = 125*(p*q*p) - (p*q*p)^2 := by
  have e : (5-p)*p = 0 := by rw [sub_mul,hp,sub_self]
  have e' : p*(5-p) = 0 := by rw [mul_sub,hp]; noncomm_ring
  have f : (5-p)*(5-p) = 5*(5-p) := by
    rw [mul_sub, e]; noncomm_ring
  unfold X Y
  refine ⟨?_,?_,?_⟩
  · rw [← mul_assoc, ← mul_assoc, mul_assoc (p*q), e, mul_zero, zero_mul, zero_mul]
  · rw [← mul_assoc, ← mul_assoc, mul_assoc ((5-p)*q), e', mul_zero, zero_mul, zero_mul]
  · rw [← mul_assoc, ← mul_assoc, mul_assoc (p*q), f]
    have q5 : p*q*q*p = p*(5*q)*p := by rw [mul_assoc p q q, hq]
    have qq : p*q*p*p*q*p = p*q*(5*p)*q*p := by rw [mul_assoc (p*q) p p, hp]
    calc
      _ = 25 * (p*q*q*p) - 5 * (p*q*p*q*p) := by noncomm_ring
      _ = 125 * (p*q*p) - (p*q*p*p*q*p) := by rw [q5,qq]; noncomm_ring
      _ = _ := by noncomm_ring
theorem from_independent (r : MonoidAlgebra ℤ G) (h : LinearIndependent ℤ (fun i : ℕ => r^i)) :
    Transcendental ℤ r := by
  rintro ⟨p,hp,e⟩
  rw [Polynomial.aeval_eq_sum_range] at e
  have hc := linearIndependent_iff'.mp h _ p.coeff e p.natDegree
    (Finset.mem_range.mpr (Nat.lt_succ_self _))
  exact Polynomial.leadingCoeff_ne_zero.mpr hp hc

theorem product (a b : G) (a5 : a^5 = 1) (b5 : b^5 = 1)
    (inf : ¬Finite (Subgroup.closure ({a,b} : Set G))) :
    Transcendental ℤ (X (norm a) (norm b) * Y (norm a) (norm b)) := by
  have h := from_independent _ (compressed a b a5 b5 inf)
  rw [(identities _ _ (norm_sq a a5) (norm_sq b b5)).2.2]
  let f : Polynomial ℤ := Polynomial.C 125 * Polynomial.X - Polynomial.X^2
  have hf : f.natDegree = 2 := by
    unfold f
    rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt]
    · simp
    · simp
  have hp : f.natDegree ≠ 0 := by rw [hf]; decide
  have hn : f ≠ 0 := fun e => hp (by rw [e]; simp)
  have hc := mem_nonZeroDivisors_iff_ne_zero.mpr
    (Polynomial.leadingCoeff_ne_zero.mpr hn)
  simpa only [f,map_sub,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,map_ofNat] using h.aeval f hp hc

#print axioms product

#print axioms norm_sq
#print axioms identities
end
end IntegralWalk
