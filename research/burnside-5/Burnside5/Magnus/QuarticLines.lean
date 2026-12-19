-- Burnside5/Magnus/QuarticLines.lean
import Std

namespace Burnside5

namespace Burnside.QuarticLines

abbrev K := Fin 5
def ks : List K := [0,1,2,3,4]
abbrev Triple := K × K × K
def triples : List Triple :=
  ks.flatMap fun p => ks.flatMap fun q => ks.map fun r => (p,q,r)

def delta (v w : K) : List K :=
  let u := 1-v+w
  [2*u-v+2*w, 3*u+2*v-w, u, v, w]

def line (a : Triple) : List (List K) :=
  let (p,q,r) := a
  ks.flatMap fun v => ks.filterMap fun w =>
    let u := 1-v+w
    if 3*(p-3)*u+2*q*v+2*r*w = 0 then some (delta v w) else none

def support (d : List K) := (d.filter (· != 0)).length
def identicallyZero (L : List (List K)) : Bool :=
  (List.range 5).any fun i => L.all fun d => d[i]! == 0

def exceptional (a : Triple) : Bool :=
  let (p,q,r) := a
  let z := p-3
  (q == 0 && r == 0) || (p == 3 && (q == 0 || r == 0)) ||
    (q == 3*z && r == 4*z) || (q == z && r == 2*z)

def generic (a : Triple) : Bool :=
  let L := line a
  L.length == 5 && !identicallyZero L

def classify (a : Triple) : Bool :=
  let (p,q,r) := a
  let L := line a
  if p == 3 && q == 0 && r == 0 then L.length == 25
  else if q == 4*(p-3) && r == p-3 then L.isEmpty
  else if exceptional a then L.length == 5 && identicallyZero L
  else generic a

theorem classification : triples.all classify = true := by native_decide
theorem genericCount : (triples.filter generic).length = 100 := by native_decide
def allProfiles := (triples.filter generic).flatMap line

theorem supportCounts :
    (List.range 6).map (fun n => (allProfiles.filter fun d => support d == n).length) =
      [0,0,0,160,100,240] := by native_decide

end Burnside.QuarticLines

end Burnside5
