-- Burnside5/Directions/HorizontalMinor.lean
import Burnside5.Directions.CoreMagnus

namespace Burnside5

namespace Burnside.HorizontalMinor
open Burnside.Product (Dense Sparse zeros sparse accumulate basis rightMul index word)

/-- Order a, aa, aaa, ab, ac, b, c, d, e, f. Repetitions indicate
  a forward difference in the same integer coordinate. -/
def tags : List (List String) :=
  [["xy"], ["xy","xy"], ["xy","xy","xy"], ["xy","xxy"],
   ["xy","xyy"], ["xxy"], ["xyy"], ["xxxy"], ["xxyy"], ["xyyy"]]

def rows : List String :=
  ["xxxxxy","xxxxxxy","xxxxxyy","xxxxyxy","xxxxxxxy","xxxxxxyy",
   "xxxxxyxy","xxxxxyyy","xxxxyxyy","xxxyxyxy"]

/-- At these degrees the fifth logarithm is simply (R - 1)^5. -/
def eval (u : Dense) : List Int := Id.run do
  let v := sparse u
  let mut w := u
  for _ in [0:4] do w := accumulate (zeros 512) (sparse w) v 1
  return rows.map fun s => w[index s]! % 5

def delta (t : Array Sparse) (u : Dense) : List String → List Int
  | [] => eval u
  | i::l => List.zipWith (fun a b => (a-b)%5)
      (delta t (rightMul u t[index i]!) l) (delta t u l)

def minor : List (List Int) :=
  let t := basis 512
  let u := word 512 "x"
  let d := tags.map (delta t u)
  (List.range 10).map fun i => d.map fun col => col[i]!

def table : List (List Int) :=
  [[1,0,0,0,0,0,0,0,0,0],
   [0,0,0,0,0,1,0,0,0,0],
   [0,0,0,0,0,0,1,0,0,0],
   [0,2,0,0,0,0,3,0,0,0],
   [0,0,0,0,0,4,0,1,0,0],
   [0,0,0,0,0,0,0,0,1,0],
   [0,1,0,1,0,4,4,0,3,0],
   [0,0,0,0,0,0,0,0,0,1],
   [0,0,0,0,1,0,3,0,0,2],
   [0,4,1,0,3,0,0,0,0,0]]

theorem actual : minor = table := by native_decide

def dot (v w : List Int) : Int := (List.zipWith (· * ·) v w).sum

theorem horizontal (a aa aaa ab ac b c d e f : Int)
    (h : ∀ row ∈ minor, dot row [a,aa,aaa,ab,ac,b,c,d,e,f] % 5 = 0) :
    a % 5 = 0 ∧ aa % 5 = 0 ∧ aaa % 5 = 0 ∧ ab % 5 = 0 ∧ ac % 5 = 0 ∧
    b % 5 = 0 ∧ c % 5 = 0 ∧ d % 5 = 0 ∧ e % 5 = 0 ∧ f % 5 = 0 := by
  rw [actual] at h
  simp [table, dot, List.zipWith] at h
  omega

end Burnside.HorizontalMinor

end Burnside5
