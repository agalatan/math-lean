-- Burnside5/Core/LocalWidth.lean
import Burnside5.Core.Support

namespace Burnside.LocalWidth
open Burnside.Support
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Two rows with nonzero total multiplier may be replaced by their
weighted mean at the cost of a scalar times one outer product. -/
theorem split {ι : Type*} (p q : K) (hpq : p + q ≠ 0) (x y : ι → K) :
    ∃ (m z : ι → K) (t : K),
      (∀ i, (p+q) * m i = p*x i + q*y i) ∧
      (∀ i j, p*x i*x j + q*y i*y j =
        (p+q)*m i*m j + t*z i*z j) := by
  let m := fun i => (p*x i + q*y i)/(p+q)
  have hm (i) : (p+q)*m i=p*x i+q*y i := by
    exact mul_div_cancel₀ _ hpq
  let t := p*q/(p+q)
  have ht : (p+q)*t=p*q := mul_div_cancel₀ _ hpq
  refine ⟨m,fun i => x i-y i,t,hm,?_⟩
  intro i j
  apply mul_left_cancel₀ hpq
  change (p+q)*(p*x i*x j+q*y i*y j) =
    (p+q)*((p+q)*m i*m j+t*(x i-y i)*(x j-y j))
  linear_combination - ((p+q)*m j) * hm i - (p*x i + q*y i) * hm j -
    ((x i-y i)*(x j-y j)) * ht

/-- A cancelling triple allows the same reduction, since any
two of its nonzero multipliers have nonzero sum. -/
theorem can_merge (p q r : K) (hr : r ≠ 0) (h : p+q+r=0) :
    p + q ≠ 0 := by
  intro hp
  rw [hp,zero_add] at h
  exact hr h

theorem scalar_classes : ∀ t : ZMod 5, ∃ d u : ZMod 5, (d=1 ∨ d=2) ∧ t=d*u*u := by
  decide

/-- Translating the three rows together is affine in the translation
whenever the three coefficients sum to zero. -/
theorem translated (p q r a b c x y z u v : K) (h : p+q+r=0) :
    p*(a+u)*(x+v)+q*(b+u)*(y+v)+r*(c+u)*(z+v) =
      (p*a*x+q*b*y+r*c*z) + u*(p*x+q*y+r*z) + v*(p*a+q*b+r*c) := by
  linear_combination u*v*h

theorem row_bound (horizontal zeros : ℕ) (hz : 1 ≤ zeros)
    (h : horizontal + 10 + zeros ≤ 27) : horizontal ≤ 16 := by omega

theorem budget (rows extra : ℕ) (h : rows ≥ 3+2*6+extra)
    (h16 : rows ≤ 16) : extra ≤ 1 := by omega
end Burnside.LocalWidth

#print axioms Burnside.LocalWidth.split
#print axioms Burnside.LocalWidth.translated
#print axioms Burnside.LocalWidth.scalar_classes
