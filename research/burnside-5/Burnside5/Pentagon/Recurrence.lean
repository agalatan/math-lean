-- Burnside5/Pentagon/Recurrence.lean
import Burnside5.Pentagon.Cycles

namespace Burnside5

namespace Pentagon.Period
open Realization Primitive Function
variable {G : Type*} [Group G]

def step (y x : G) : G := (x^3*y)^2*y^2
def stepPair (p : G × G) : G × G := (step p.2 p.1,p.2)
theorem cube (h : Five G) (a : G) : a^3 = (a^2)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one,←pow_add,h]

theorem stepPair_eq (h : Five G) (p : G × G) : stepPair p = byConj p.2 (F p) := by
  apply Prod.ext
  · simp only [stepPair,step,F,byConj,cube h,pow_two]
    have e : p.2*p.2*p.2 = (p.2*p.2)⁻¹ := by simpa [pow_succ] using cube h p.2
    simp only [mul_assoc]
    rw [← mul_assoc p.2 p.2 p.2,e]
    group
  · simp [stepPair,F,byConj,mul_assoc]

theorem F_conj (v : G) : Function.Commute F (byConj v) := by
  intro p
  apply Prod.ext <;> simp only [F,byConj,pow_two]
  group

theorem stepPair_iter (h : Five G) (p : G × G) (n : ℕ) :
    stepPair^[n] p = byConj (p.2^n) (F^[n] p) := by
  induction n generalizing p with
  | zero => simp [byConj_one]
  | succ n ih =>
    rw [iterate_succ_apply,ih,stepPair_eq h,(F_conj _).iterate_left n (F p),byConj_mul]
    change byConj ((p.2*p.2*p.2⁻¹)^n * p.2) (F^[n] (F p)) = _
    rw [mul_inv_cancel_right,←pow_succ,←iterate_succ_apply]

theorem step_iter (x y : G) (n : ℕ) : stepPair^[n] (x,y) = ((step y)^[n] x,y) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',ih,iterate_succ_apply']; rfl

theorem step5 (h : Five G) (x y : G) : (step y)^[5] x =
    (ev h (x,y) z)⁻¹ * x * ev h (x,y) z := by
  have H := stepPair_iter h (x,y) 5
  rw [step_iter,h,byConj_one,F5 h] at H
  simpa only [byConj,inv_inv] using congrArg Prod.fst H

theorem step25 (h : Five G) (x y : G) : (step y)^[25] x = x := by
  have H := stepPair_iter h (x,y) 25
  have q : F^[25] (x,y) = (x,y) := F25 h _
  rw [step_iter,q,show (25:ℕ) = 5*5 by rfl,pow_mul,h,byConj_one] at H
  exact congrArg Prod.fst H

end Pentagon.Period

end Burnside5
