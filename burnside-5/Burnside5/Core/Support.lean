-- Burnside5/Core/Support.lean
import Burnside5.Core.Fiber
import Mathlib.Tactic.LinearCombination

namespace Burnside.Support
abbrev K := ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem midpoint (w a b c d : K) :
    2 * (w * (a*c-b*d)) =
      (w*(a-b))*(c+d) + (w*(c-d))*(a+b) := by ring

theorem vanish_two (p q x y u v : K) (hp : p ≠ 0) (hq : q ≠ 0) (hxy : x ≠ y)
    (h : p*u+q*v=0) (h' : p*x*u+q*y*v=0) : u=0 ∧ v=0 := by
  constructor
  · have w : (p*(x-y))*u=0 := by linear_combination h' - y*h
    exact (mul_eq_zero.mp w).resolve_left (mul_ne_zero hp (sub_ne_zero.mpr hxy))
  · have w : (q*(x-y))*v=0 := by linear_combination x*h - h'
    exact (mul_eq_zero.mp w).resolve_left (mul_ne_zero hq (sub_ne_zero.mpr hxy))

theorem three (p q r a b c x y z : K) (hq : q ≠ 0) (hr : r ≠ 0) (hbc : b ≠ c)
    (m : p+q+r=0) (u : p*a+q*b+r*c=0)
    (v : p*x+q*y+r*z=0) (w : p*a*x+q*b*y+r*c*z=0) : y=x ∧ z=x := by
  have t := vanish_two q r b c (y-x) (z-x) hq hr hbc
    (by linear_combination v - x*m) (by linear_combination w - x*u)
  exact ⟨sub_eq_zero.mp t.1, sub_eq_zero.mp t.2⟩

/-- Use two distinct sites in the last positions. The three
vanishing moments force the first two sites to differ as well. -/
theorem four (p q r s a b c d x y z w : K) (hr : r ≠ 0) (hs : s ≠ 0)
    (hcd : c ≠ d)
    (m : p+q+r+s=0) (u : p*a+q*b+r*c+s*d=0)
    (v : p*a^2+q*b^2+r*c^2+s*d^2=0)
    (g : p*x+q*y+r*z+s*w=0) (h : p*a*x+q*b*y+r*c*z+s*d*w=0) :
    ∃ A B : K, x=A+B*a ∧ y=A+B*b ∧ z=A+B*c ∧ w=A+B*d := by
  have hab : a ≠ b := by
    rintro rfl
    have t := vanish_two r s c d (c-a) (d-a) hr hs hcd
      (by linear_combination u - a*m) (by linear_combination v - a*u)
    exact hcd ((sub_eq_zero.mp t.1).trans (sub_eq_zero.mp t.2).symm)
  let B := (x-y)/(a-b)
  let A := x - B*a
  have hB : B*(a-b) = x-y := div_mul_cancel₀ _ (sub_ne_zero.mpr hab)
  have ex : x = A+B*a := by dsimp [A]; ring
  have ey : y = A+B*b := by dsimp [A]; linear_combination hB
  have t := vanish_two r s c d (z-(A+B*c)) (w-(A+B*d)) hr hs hcd
    (by linear_combination g - A*m - B*u - p*ex - q*ey)
    (by linear_combination h - A*u - B*v - p*a*ex - q*b*ey)
  exact ⟨A,B,ex,ey,sub_eq_zero.mp t.1,sub_eq_zero.mp t.2⟩

/-- On the unique triple, raw second moment and i-moment agree.
This gives m_{xi} = 2m_{bbx}, with the binomial doubled on the right. -/
theorem triple_mixed (p q r a b c x y z i j k : K)
    (hq : q ≠ 0) (hr : r ≠ 0) (hbc : b ≠ c)
    (m : p+q+r=0) (u : p*a+q*b+r*c=0)
    (v : p*x+q*y+r*z=0) (w : p*a*x+q*b*y+r*c*z=0)
    (h : p*i+q*j+r*k=p*a^2+q*b^2+r*c^2) :
    p*x*i+q*y*j+r*z*k=p*(a^2-a)*x+q*(b^2-b)*y+r*(c^2-c)*z := by
  obtain ⟨hy, hz⟩ := three p q r a b c x y z hq hr hbc m u v w
  rw [hy, hz]
  linear_combination x*h + x*u

/-- The nonconstant four-row line contributes zero to any mixed
second moment between two digits having zero mass and first moment. -/
theorem four_mixed (p q r s a b c d x y z w i j k l : K)
    (hr : r ≠ 0) (hs : s ≠ 0) (hcd : c ≠ d)
    (m : p+q+r+s=0) (u : p*a+q*b+r*c+s*d=0)
    (v : p*a^2+q*b^2+r*c^2+s*d^2=0)
    (g : p*x+q*y+r*z+s*w=0) (h : p*a*x+q*b*y+r*c*z+s*d*w=0)
    (g' : p*i+q*j+r*k+s*l=0) (h' : p*a*i+q*b*j+r*c*k+s*d*l=0) :
    p*x*i+q*y*j+r*z*k+s*w*l=0 := by
  obtain ⟨A,B,hx,hy,hz,hw⟩ := four p q r s a b c d x y z w hr hs hcd m u v g h
  rw [hx, hy, hz, hw]
  linear_combination A*g' + B*h'

end Burnside.Support

#print axioms Burnside.Support.triple_mixed
#print axioms Burnside.Support.four_mixed
#print axioms Burnside.Support.three
#print axioms Burnside.Support.four
#print axioms Burnside.Support.midpoint
