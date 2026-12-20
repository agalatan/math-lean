-- codex-2f29. Prime-ring identities used in the one-unit test.
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Group

namespace Burnside5.Burnside.Corner
variable {R : Type*} [Ring R]

def PrimeTest (R : Type*) [Ring R] : Prop :=
  ∀ a b : R, (∀ z : R, a*z*b = 0) → a = 0 ∨ b = 0

def Link (a b t : R) : Prop := ∀ r : R, a*r*t*b = a*t*r*b

theorem Link.corner {a b t : R} (p : PrimeTest R) (h : Link a b t) (s : R) :
    Commute t (b*s*a) := by
  by_cases ha : a = 0
  · rw [ha,mul_zero]; exact Commute.zero_right _
  by_cases hb : b = 0
  · rw [hb,zero_mul,zero_mul]; exact Commute.zero_right _
  change t*(b*s*a) = b*s*a*t
  apply sub_eq_zero.mp
  apply (p _ b ?_).resolve_right hb
  intro v
  apply (p a _ ?_).resolve_left ha
  intro u
  have e : a*u*t*b*(s*a*v*b) = a*(u*b*s*a*v)*t*b := by
    rw [h u,h (u*b*s*a*v)]
    simp only [mul_assoc]
  have f : a*(u*b*s*a)*v*t*b = a*(u*b*s*a)*t*v*b := by
    -- The rightmost a comes after b*s, so use h v at the inner occurrence.
    simpa only [mul_assoc] using congrArg (fun z => a*u*b*s*z) (h v)
  simp only [mul_sub,sub_mul,mul_assoc,sub_eq_zero]
  simp only [mul_assoc] at e f
  exact e.trans f

theorem Link.self {a b t : R} (p : PrimeTest R) (h : Link a b t) (hb : b ≠ 0) :
    a*t*a = a*a*t := by
  apply sub_eq_zero.mp
  apply (p _ b ?_).resolve_right hb
  intro u
  rw [sub_mul,sub_mul,sub_eq_zero]
  calc
    _ = a*(a*u)*t*b := by rw [h (a*u)]; simp only [mul_assoc]
    _ = a*(a*u*t*b) := by simp only [mul_assoc]
    _ = _ := by rw [h u]; simp only [mul_assoc]

#print axioms Link.corner
#print axioms Link.self

end Burnside5.Burnside.Corner
