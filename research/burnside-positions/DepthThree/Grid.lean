-- codex-2f29. Restore the two missing coefficients over the prime field.
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.BigOperators.Fin

namespace Burnside5.Burnside.Grid
abbrev K := ZMod 5
abbrev I := Fin 5

/-- Coefficients in t of (1-t²)^a (1+t)^b, modulo t^5. -/
def h (a b : K) (i : I) : K :=
  match i.val with
  | 0 => 1
  | 1 => b
  | 2 => 3*b*(b-1)-a
  | 3 => b*(b-1)*(b-2)-a*b
  | _ => -(b*(b-1)*(b-2)*(b-3))-3*a*b*(b-1)+3*a*(a-1)

def weight (six : Bool) (a b : K) : K :=
  if six then 3 else 2*a+2+b+b*b

/-- Coefficients of z^5 and z^6 in a product of three coordinates
of 1-z t² + 3z(z-1)t⁴. -/
def high (six : Bool) (i j k : I) : K :=
  if i = 4 ∧ j = 4 ∧ k = 4 then (if six then 2 else 4)
  else if ¬six ∧ ((i = 2 ∧ j = 4 ∧ k = 4) ∨ (i = 4 ∧ j = 2 ∧ k = 4) ∨
    (i = 4 ∧ j = 4 ∧ k = 2)) then 1 else 0

def s5 (f : K → K) := f 0 + f 1 + f 2 + f 3 + f 4

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem triple : ∀ (six : Bool) (i j k : I),
    s5 (fun a => s5 (fun b => weight six a b * (h a b i * h a b j * h a b k))) =
      high six i j k := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem pair : ∀ (six : Bool) (i j : I),
    s5 (fun a => s5 (fun b => weight six a b * (h (-a) (-b) i * h (-a) (-b) j))) =
      0 := by decide +kernel

#print axioms triple
#print axioms pair
end Burnside5.Burnside.Grid
