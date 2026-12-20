-- codex-2f29. An integral obstruction to adapting Adian VII to exponent five.
import Mathlib.Tactic.Group
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.GroupTheory.Subgroup.Center

namespace Fifth
variable {E A : Type*} [Group E] [AddCommGroup A]

structure Trace (E A : Type*) [Group E] [AddCommGroup A] where
  t : E → A
  central : ∀ a x : E, Commute (a^5) x
  rot : ∀ a x, t (a*x) = t (x*a)
  inv : ∀ x, t x⁻¹ = -t x
  shift : ∀ a x, t (a^5*x) = 5 • t a + t x
  pow : ∀ a (n : ℕ), t (a ^ n) = n • t a

variable (q : Trace E A)

def H (a x : E) := q.t (x^3 * a⁻¹ * x^2 * a⁻¹)
def Y (x a : E) := q.t (x^2 * a^2) - 2 • q.t (x*a)
def P (x a : E) := H q (x^2) (x*a) + H q (x^2) a - 10 • q.t a

theorem shift3 (u v : E) :
    q.t (u^3 * v) = 5 • q.t u - q.t (v⁻¹ * u^2) := by
  rw [show u^3 * v = u^5 * (v⁻¹ * u^2)⁻¹ by group,q.shift,q.inv,sub_eq_add_neg]

theorem Hstep (a x : E) :
    H q a (a*x) = H q a x + 5 • (q.t (x^2*a) - 2 • q.t x) := by
  have p : H q a (a*x) = q.t ((x^2*a)^3*x⁻¹) := by
    unfold H
    rw [show (a*x)^3*a⁻¹*(a*x)^2*a⁻¹ = (a*x*a) * (x*a*x^2*a*x*a⁻¹) by simp only [pow_succ,pow_zero,one_mul]; group,
      q.rot (a*x*a),show x*a*x^2*a*x*a⁻¹*(a*x*a) = x⁻¹*(x^2*a)^3 by simp only [pow_succ,pow_zero,one_mul]; group,q.rot]
  have r : q.t (x*(x^2*a)^2) = 10 • q.t x - H q a x := by
    rw [show x*(x^2*a)^2 = x^3 * (a*x^2*a) by simp only [pow_succ,pow_zero,one_mul]; group,shift3,
      show (a*x^2*a)⁻¹ * x^2 = a⁻¹ * (x⁻¹^2*a⁻¹*x^2) by simp only [pow_succ,pow_zero,one_mul]; group,
      q.rot a⁻¹,show x⁻¹^2*a⁻¹*x^2*a⁻¹ = (x⁻¹)^5 * (x^3*a⁻¹*x^2*a⁻¹) by simp only [pow_succ,pow_zero,one_mul]; group,
      q.shift,q.inv]
    unfold H
    abel
  rw [p,shift3,inv_inv,r]
  abel

theorem Pstep (x a : E) :
    P q x (x*a) - P q x a = 5 • Y q x a := by
  unfold P Y
  rw [← mul_assoc x x a,← sq x,Hstep,q.rot (a^2)]
  abel

theorem Hshift (u x a : E) : H q u (x^5*a) = 25 • q.t x + H q u a := by
  unfold H
  have h : Commute ((x^5)^2) (a^3*u⁻¹) := (q.central _ _).pow_left 2
  rw [(q.central x a).mul_pow,(q.central x a).mul_pow,
    mul_assoc ((x^5)^3) (a^3),mul_assoc ((x^5)^3) (a^3*u⁻¹),
    ← mul_assoc (a^3*u⁻¹) ((x^5)^2), ← h.eq,mul_assoc ((x^5)^2),← mul_assoc ((x^5)^3) ((x^5)^2),← pow_add,
    mul_assoc ((x^5)^(3+2)),q.shift,q.pow]
  abel

theorem Pperiod (x a : E) : P q x (x^5*a) = P q x a := by
  unfold P
  rw [← mul_assoc x (x^5),← (q.central x x).eq,mul_assoc,Hshift,Hshift,q.shift]
  abel

theorem Yperiod (x a z : E) : Y q (z^5*x) a = Y q x a := by
  unfold Y
  rw [(q.central z x).mul_pow,← pow_mul,Nat.mul_comm, pow_mul,
    mul_assoc ((z^2)^5),q.shift,q.pow,mul_assoc (z^5),q.shift]
  abel

theorem Ysymm (x a : E) : Y q x a = Y q a x := by
  unfold Y
  rw [q.rot (x^2),q.rot x]

theorem rotinv (u v : E) : q.t (u⁻¹*v⁻¹) = -q.t (u*v) := by
  rw [q.rot,← mul_inv_rev,q.inv]

theorem Ypair0 (x a : E) :
    Y q (a^2*x) (((a^2*x)⁻¹)^2*a) = -Y q x a := by
  unfold Y
  rw [show (a^2*x)^2 * (((a^2*x)⁻¹)^2*a)^2 = (a*x⁻¹) * (a⁻¹^2*x⁻¹*a⁻¹) by
        simp only [pow_succ,pow_zero,one_mul]; group,
      q.rot (a*x⁻¹),show a⁻¹^2*x⁻¹*a⁻¹*(a*x⁻¹) = (x^2*a^2)⁻¹ by
        simp only [pow_succ,pow_zero,one_mul]; group,q.inv,
      show a^2*x*(((a^2*x)⁻¹)^2*a) = x⁻¹*a⁻¹ by
        simp only [pow_succ,pow_zero,one_mul]; group,rotinv]
  abel

theorem Ypair1 (x a : E) :
    Y q (a*x) (((a*x)⁻¹)^3*a) = -Y q x (x*a) := by
  unfold Y
  rw [show (a*x)^2 * (((a*x)⁻¹)^3*a)^2 = x⁻¹^2 * (a⁻¹*x⁻¹*a⁻¹*x⁻¹) by
        simp only [pow_succ,pow_zero,one_mul]; group,
      q.rot (x⁻¹^2),show a⁻¹*x⁻¹*a⁻¹*x⁻¹*x⁻¹^2 = (x^2*(x*a)^2)⁻¹ by
        simp only [pow_succ,pow_zero,one_mul]; group,q.inv,
      show a*x*(((a*x)⁻¹)^3*a) = x⁻¹*(x*a)⁻¹ by
        simp only [pow_succ,pow_zero,one_mul]; group,rotinv]
  abel

theorem Ymiddle (x a : E) : Y q (a*x) ((a*x)⁻¹*a) = Y q x (x⁻¹*a) := by
  unfold Y
  rw [show (a*x)^2*((a*x)⁻¹*a)^2 = a*(x*a*x⁻¹) by
        simp only [pow_succ,pow_zero,one_mul]; group,
      q.rot a,show x*a*x⁻¹*a = x^2*(x⁻¹*a)^2 by
        simp only [pow_succ,pow_zero,one_mul]; group,
      mul_inv_cancel_left,mul_inv_cancel_left]

#print axioms shift3
#print axioms Hstep
#print axioms Pstep
#print axioms Hshift
#print axioms Pperiod
#print axioms Yperiod
#print axioms Ysymm
#print axioms rotinv
#print axioms Ypair0
#print axioms Ypair1
#print axioms Ymiddle
end Fifth
