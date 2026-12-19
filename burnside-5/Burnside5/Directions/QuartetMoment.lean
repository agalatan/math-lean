-- Burnside5/Directions/QuartetMoment.lean
import Std

namespace Burnside5

namespace Burnside.QuartetMoment

abbrev K := Fin 5
def third (t : K) := t*(t-1)*(t-2)
def moment (f : K → K) := f 1+2*f 2+3*f 3+4*f 4

theorem sum_third : ∀ a : K, moment (fun t => third (a+t)) = 4 := by native_decide
theorem mixed_third : ∀ a b w : K,
    moment (fun t => w*b*third (a+t)) = 4*b*w := by native_decide

theorem mixed_third_nonzero : ∀ a b w : K, b ≠ 0 → w ≠ 0 →
    moment (fun t => w*b*third (a+t)) ≠ 0 := by native_decide

def binom (k : Nat) (t : K) : K :=
  match k with
  | 0 => 1
  | 1 => t
  | 2 => 3*t*(t-1)
  | 3 => third t
  | 4 => 4*t*(t-1)*(t-2)*(t-3)
  | _ => 0

/-- All positive-degree cubic monomials through total degree four on a
    constant-b affine line are accounted for by exactly three types. -/
theorem all_pure : ∀ a b : K, ∀ i j : Fin 5, i.val+j.val ≤ 4 →
    moment (fun t => binom i.val b * binom j.val (a+t)) =
      if j.val = 4 then 4-a else if j.val = 3 then 4*binom i.val b else 0 := by native_decide

end Burnside.QuartetMoment

end Burnside5
