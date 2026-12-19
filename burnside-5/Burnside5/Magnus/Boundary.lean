-- Burnside5/Magnus/Boundary.lean
import Std

namespace Burnside5

namespace Burnside.Boundary
abbrev K := Fin 5

/-- The nonzero weights along an affine line with vanishing moments
    of orders 0, 1, 2 must coincide at all five field elements. -/
theorem quintet_weights : ∀ a b c d e : K,
    a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → e ≠ 0 →
    a+b+c+d+e = 0 → b+2*c+3*d+4*e = 0 → b+4*c+4*d+e = 0 →
    a=b ∧ b=c ∧ c=d ∧ d=e := by
  native_decide

theorem triple_weights : ∀ a b c : K, a ≠ 0 → b ≠ 0 → c ≠ 0 →
    a+b+c = 0 → a=b ∨ b=c ∨ c=a := by
  native_decide

/-- Test one digit at a time on the three members of a zero-mass cell. -/
theorem triple_agreement : ∀ a b c x y z : K,
    a ≠ 0 → b ≠ 0 → c ≠ 0 → a+b+c = 0 →
    a*x+b*y+c*z = 0 → a*x*x+b*y*y+c*z*z = 0 → x=y ∧ y=z := by
  native_decide

/-- The correction for a doubled cell, in ordinary square coordinates. -/
theorem double_variance : ∀ a x y : K,
    a*x*x+(1-a)*y*y - (a*x+(1-a)*y)*(a*x+(1-a)*y) =
      a*(1-a)*(x-y)*(x-y) := by
  native_decide

/-- A common center and half-difference on the first two members. -/
theorem triple_covariance : ∀ r m n x y u v : K,
    r*((m+x)*(n+y)+(m-x)*(n-y)-2*u*v) =
      3*(m+u)*(2*r*(n-v))+3*(n+v)*(2*r*(m-u))+2*r*x*y := by
  native_decide

theorem pair_product : ∀ r x y u v : K,
    r*(x*u-y*v) = 3*(x+y)*(r*(u-v))+3*(u+v)*(r*(x-y)) := by
  native_decide

/-- Ordered multiplicities, after reserving two rows on each line. -/
theorem partitions (a b c d e : Nat) (hab : a ≥ b) (hbc : b ≥ c)
    (hcd : c ≥ d) (hde : d ≥ e) (he : e ≥ 2) (hs : a+b+c+d+e=14) :
    (a,b,c,d,e) = (6,2,2,2,2) ∨ (a,b,c,d,e) = (5,3,2,2,2) ∨
    (a,b,c,d,e) = (4,4,2,2,2) ∨ (a,b,c,d,e) = (4,3,3,2,2) ∨
    (a,b,c,d,e) = (3,3,3,3,2) := by
  simp only [Prod.mk.injEq]
  omega

/-- Count the normalized split tables after the cubic tests. -/
def settings : List (K × K × K × K × K) :=
  let f := List.finRange 5
  f.flatMap fun p => f.flatMap fun q => f.flatMap fun s =>
    f.flatMap fun w => f.filterMap fun r =>
      if ((w = 2 ∧ r ≠ 0) ∨ (w = 3 ∧ (r = 1 ∨ r = 2))) ∧
          p*q = (1+3*s)*w*(1-w)*r*r then some (p,q,s,w,r)
      else none

def outerCount (k : K × K × K × K × K) : Nat :=
  let (_,q,_,w,r) := k
  let f := List.finRange 5
  let us := f.filter fun u => q != 0 || u == (if w = 2 then r else 0)
  let ts := f.filter fun t =>
    if q = 0 then true
    else if w = 2 then t != 2
    else r*r == q*q || t == 2
  us.length * ts.length

theorem vertical_count : settings.length = 150 := by native_decide
theorem outer_count : (settings.map outerCount).sum = 2350 := by native_decide
theorem distribution : ([5,20,25].map fun n =>
    (settings.filter fun k => outerCount k == n).length) = [50,80,20] := by
  native_decide

end Burnside.Boundary

end Burnside5
