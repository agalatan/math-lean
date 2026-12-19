-- Burnside5/Directions/PathCoefficient.lean
import Lean.Data.Json

namespace Burnside5

/-! Read the two certificates themselves. In dimension 15, color the
superdiagonal by the desired monomial. The (0,14) entry of a series
then reads just the coefficient of that word. All arithmetic is in ℤ. -/
namespace Burnside.PathCoefficient
open Lean

abbrev Mat := Array Int
def zero : Mat := Array.replicate 225 0

/-- Store the strictly upper triangular part of a unipotent matrix. -/
def mul (a b : Mat) : Mat := Id.run do
  let mut c := a
  for i in [0:14] do
    for j in [i+1:15] do
      let x := a[15*i+j]!
      let y := b[15*i+j]!
      if y != 0 then c := c.set! (15*i+j) (c[15*i+j]! + y)
      if x == 0 then continue
      for k in [j+1:15] do
        let z := b[15*j+k]!
        if z != 0 then c := c.set! (15*i+k) (c[15*i+k]! + x*z)
  return c

def inv (a : Mat) : Mat := Id.run do
  let mut u := zero
  for r in [0:14] do
    let i := 13-r
    for j in [i+1:15] do
      let mut s := a[15*i+j]!
      for k in [i+1:j] do
        s := s + a[15*i+k]! * u[15*k+j]!
      u := u.set! (15*i+j) (-s)
  return u

def pow (a : Mat) (k : Int) : Mat := Id.run do
  if a == zero then return zero
  let mut r := zero
  let mut p := if k < 0 then inv a else a
  let mut e := k.natAbs
  for _ in [0:e.log2+1] do
    if e % 2 == 1 then r := mul r p
    e := e / 2
    if e == 0 then break
    p := mul p p
  return r

def gen (n : Nat) (x : Bool) : Mat := Id.run do
  let mut u := zero
  for i in [0:14] do
    if decide (i < n) == x then u := u.set! (15*i+i+1) 1
  return u

def ly (w : List Char) : Bool :=
  !w.isEmpty && (List.range (w.length-1)).all (fun i => decide (w < w.drop (i+1)))

def bracket (n : Nat) : Nat → List Char → Option Mat
  | 0, _ => none
  | _+1, ['x'] => some (gen n true)
  | _+1, ['y'] => some (gen n false)
  | fuel+1, w => do
    guard (ly w)
    let cut ← (List.range w.length).find? fun j => j > 0 && ly (w.drop j)
    let a ← bracket n fuel (w.take cut)
    let b ← bracket n fuel (w.drop cut)
    if a == zero || b == zero then return zero
    return mul (mul (inv a) (inv b)) (mul a b)

def readExponent (j : Json) : Option Int :=
  j.getInt?.toOption <|> (j.getStr?.toOption.bind String.toInt?)

def discrepancy (data : String) (width n : Nat) : Option Int := do
  let file ← (Json.parse data).toOption
  let s ← ((file.getObjVal? "Z").bind Json.getStr?).toOption
  guard (s == "YxyxYXyxYxyXYXyXXYxyxYXyxYxyXYXyxYxyxYXyXXYxyXYXyx")
  let mut goal := zero
  for c in s.toList do
    let g := gen n (c.toLower == 'x')
    goal := mul goal (if c.isUpper then inv g else g)
  let roots ← ((file.getObjVal? "roots").bind Json.getArr?).toOption
  guard (roots.size == width)
  let mut cache : Std.HashMap String Mat := {}
  let mut result := zero
  for root in roots do
    let entries ← root.getArr?.toOption
    let mut u := zero
    for j in entries do
      let pair ← j.getArr?.toOption
      guard (pair.size == 2)
      let w ← pair[0]!.getStr?.toOption
      let k ← readExponent pair[1]!
      if !cache.contains w then
        let g ← bracket n 14 w.toList
        cache := cache.insert w g
      u := mul u (pow (cache.getD w zero) k)
    result := mul result (pow u 5)
  return result[14]! - goal[14]!

def product24 := include_str "../../data/directions/Product-13-24.json"
def product41 := include_str "../../data/directions/Product-14-41.json"

theorem failure : discrepancy product24 24 13 = some (-2069146552025576379629385) := by
  native_decide
theorem modular_failure :
    (discrepancy product24 24 12).map (fun v => v % 5) = some 4 := by native_decide
theorem agrees : discrepancy product41 41 13 = some 0 ∧
                 discrepancy product41 41 12 = some 0 := by native_decide
end Burnside.PathCoefficient

end Burnside5
