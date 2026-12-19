-- Burnside5/Core/CoverMatrix.lean
import Std

namespace Burnside5

/-! The finite calculation in the cyclic-cover obstruction to short
products. Coordinates of UT(4,5) are listed in the order 12,23,34,13,24,14.
The group-theoretic passage to these matrices is in the paper. -/
namespace Burnside.CoverMatrix

abbrev K := Fin 5
structure U where
  a : K
  b : K
  c : K
  d : K
  e : K
  f : K
deriving DecidableEq, BEq

def mul (x y : U) : U :=
  ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d+x.a*y.b,x.e+y.e+x.b*y.c,
   x.f+y.f+x.a*y.e+x.d*y.c⟩

def inv (x : U) : U :=
  ⟨-x.a,-x.b,-x.c,x.a*x.b-x.d,x.b*x.c-x.e,
    x.a*x.e+x.d*x.c-x.a*x.b*x.c-x.f⟩

def shift (x s : U) := mul (mul (inv s) x) s

def diff : List U → List U
  | [] => []
  | [_] => []
  | x::y::zs => mul (inv x) y :: diff (y::zs)

def mat (a b : K) : U := ⟨a,a,b,0,0,0⟩

def test (t d e f : K) : Bool :=
  let s : U := ⟨t,t,t,d,e,f⟩
  let A := mat 1 0
  let B := mat 0 1
  let C := if t == 0 then mat 4 2 else mat 0 0
  let D := mat 0 0
  let E := if t == 0 then mat 1 3 else mat 0 0
  let row := [A,B,C,D,E,shift A s,shift B s,shift C s]
  match diff (diff (diff (diff (diff (diff row))))) with
  | [x,y] =>
    let z := mul (inv x) y
    x.a == 0 && x.b == 0 && x.c == 0 &&
      (if t == 0 then x.d == 0 && x.e == 0 && z == (⟨0,0,0,0,0,2⟩ : U)
       else z.a == 0 && z.b == 0 && z.c == 0 && z.d == 0 && z.e == 3*t)
  | _ => false

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem all_cases : ∀ t d e f : K, test t d e f = true := by decide +kernel

end Burnside.CoverMatrix

end Burnside5
