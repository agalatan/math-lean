-- Burnside5/Magnus/Conic.lean
import Std

namespace Burnside5

namespace Burnside.Conic

abbrev K := Fin 5
abbrev V := K × K × K

def points : List V :=
  (List.finRange 5).flatMap fun x =>
    (List.finRange 5).flatMap fun y =>
      (List.finRange 5).map fun z => (x,y,z)

def e : V := (1,4,2)
def origin : V := (0,0,0)
def Q (p : V) : K :=
  let (x,y,z) := p
  x*y+x*z+3*y*z

def lin (s t : K) (p q : V) : V :=
  (s*p.1+t*q.1,s*p.2.1+t*q.2.1,s*p.2.2+t*q.2.2)

def along (p q : V) : Bool :=
  (List.finRange 5).any fun t => lin t 0 q origin == p

def tangent (p : V) : Bool := p.1 + 2*p.2.1 + 3*p.2.2 == (0 : K)
def admissible (c b : V) : Bool :=
  if Q c != 0 then false
  else if c == origin then Q b != 0 || along b e
  else if along b c then false
  else if along c e then tangent b
  else (List.finRange 5).any fun s =>
    (List.finRange 5).any fun t => lin s t c e == b

theorem conic : (points.filter (fun c => Q c == 0)).length = 25 := by
  native_decide
theorem counts : points.all (fun c =>
    (points.filter (admissible c)).length ==
    (if c == origin then 105 else if Q c == 0 then 20 else 0)) = true := by
  native_decide
theorem total : ((points.map fun c => (points.filter (admissible c)).length).sum) = 585 := by
  native_decide

theorem mixed_independent : ∀ a b x y : K, b ≠ 0 →
    x*a + y*b = 0 → x*(3*b) = 0 → x = 0 ∧ y = 0 := by
  native_decide

end Burnside.Conic

end Burnside5
