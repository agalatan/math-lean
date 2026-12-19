-- Burnside5/Core/Gram.lean
import Burnside5.Core.Support

namespace Burnside5

namespace Burnside.Gram
open Burnside.Support
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Center b and e at the fourth row. -/
theorem centered (p q r x y z u v w : K)
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hs : p+q+r ≠ 0)
    (hb : p*x+q*y+r*z = 0) (he : p*u+q*v+r*w = 0)
    (B : p*x^2+q*y^2+r*z^2 ≠ 0) (E : p*u^2+q*v^2+r*w^2 = 0)
    (H : p*x*u+q*y*v+r*z*w = 0) : u=0 ∧ v=0 ∧ w=0 := by
  have a : r*(x*w-z*u) = -q*(x*v-y*u) := by linear_combination x*he - u*hb
  have b : r*(y*w-z*v) = p*(x*v-y*u) := by linear_combination y*he - v*hb
  have d : p*q*(x*v-y*u)^2 + p*r*(x*w-z*u)^2 + q*r*(y*w-z*v)^2 = 0 := by
    linear_combination (p*x^2+q*y^2+r*z^2)*E - (p*x*u+q*y*v+r*z*w)*H
  have g : (p*q*(p+q+r))*(x*v-y*u)^2 = 0 := by
    linear_combination r*d - p*(r*(x*w-z*u)-q*(x*v-y*u))*a -
      q*(r*(y*w-z*v)+p*(x*v-y*u))*b
  have h : x*v-y*u=0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp g).resolve_left (mul_ne_zero (mul_ne_zero hp hq) hs))
  rw [h, mul_zero] at a b
  have ac := (mul_eq_zero.mp a).resolve_left hr
  have bc := (mul_eq_zero.mp b).resolve_left hr
  have u0 : (p*x^2+q*y^2+r*z^2)*u=0 := by linear_combination x*H - q*y*h - r*z*ac
  have v0 : (p*x^2+q*y^2+r*z^2)*v=0 := by linear_combination y*H + p*x*h - r*z*bc
  have w0 : (p*x^2+q*y^2+r*z^2)*w=0 := by linear_combination z*H + p*x*ac + q*y*bc
  exact ⟨(mul_eq_zero.mp u0).resolve_left B, (mul_eq_zero.mp v0).resolve_left B,
    (mul_eq_zero.mp w0).resolve_left B⟩

theorem isotropic (p q r s a b c d x y z w : K)
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (m : p+q+r+s=0) (l : p*a+q*b+r*c+s*d=0) (k : p*x+q*y+r*z+s*w=0)
    (B : p*a^2+q*b^2+r*c^2+s*d^2 ≠ 0)
    (E : p*x^2+q*y^2+r*z^2+s*w^2=0) (H : p*a*x+q*b*y+r*c*z+s*d*w=0) :
    x=w ∧ y=w ∧ z=w := by
  have h := centered p q r (a-d) (b-d) (c-d) (x-w) (y-w) (z-w) hp hq hr
    (by intro h; apply hs; linear_combination m-h)
    (by linear_combination l - d*m)
    (by linear_combination k - w*m)
    (by intro h; apply B; linear_combination h + 2*d*l - d^2*m)
    (by linear_combination E - 2*w*k + w^2*m)
    (by linear_combination H - d*k - w*l + d*w*m)
  exact ⟨sub_eq_zero.mp h.1, sub_eq_zero.mp h.2.1, sub_eq_zero.mp h.2.2⟩

end Burnside.Gram

end Burnside5
