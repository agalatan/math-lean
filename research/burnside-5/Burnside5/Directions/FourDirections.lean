-- Burnside5/Directions/FourDirections.lean
import Burnside5.Directions.CoreMagnus

namespace Burnside5

namespace Burnside.FourDirections
open Burnside.Product

abbrev Test := List (Nat × Int)
def decodeTest (s : String) : Test :=
  (s.splitOn " ").map fun tok => (index (tok.drop 1).toString, (tok.take 1).toString.toInt!)

def eval (d : Test) (v : Dense) : Int :=
  (d.foldl (fun x z => x + z.2 * v[z.1]!) 0) % 5

def reduce5 (a : Dense) : Sparse := sparse (a.map (fun x => x % 5))

/-- The signed fifth logarithm of a root whose positive part is u. -/
def ell (u : Dense) : Dense := Id.run do
  let r := reduce5 u
  let mut p := r
  for i in [0:4] do
    p := reduce5 (accumulate (zeros (2^(10+i))) p r 1)
  let mut s := accumulate (zeros 8192) p p 2
  for t in p do
    let x := s[t.code]! + t.coeff
    s := s.set! t.code x
  return s

abbrev Lifts := Array (Nat × Sparse)
def lifts : Lifts := Id.run do
  let tab := basis 512
  let mut out : Lifts := #[]
  for d in [2:9] do
    for i in [2^d:2^(d+1)] do
      if !tab[i]!.isEmpty then out := out.push (d,tab[i]!)
    if d == 5 then
      out := out.push (5,signedPow 512 tab[2]! 5)
      out := out.push (5,signedPow 512 tab[3]! 5)
  return out

/-- Sorted occurrences in the binomial interpolation set.
    No digit has more than four occurrences. -/
def grid (a : Lifts) (start budget base : Nat) (r : Dense) : Array Dense := Id.run do
  let mut out := #[r]
  for _hk : k in [start:a.size] do
    let (d,q) := a[k]!
    if d > budget + base then break
    let mut u := r
    for e in [1:5] do
      if e*(d-base) > budget then break
      u := rightMul u q
      out := out ++ grid a (k+1) (budget-e*(d-base)) base u
  return out
termination_by a.size - start
decreasing_by
  have low : start ≤ k := _hk.1
  have high : k < a.size := _hk.2.1
  omega

def test (f : Test) (reps : List String) : Bool := Id.run do
  let a := lifts
  if eval f (word 8192 target) != 1 then return false
  let active := grid a 1 2 2 (rightMul (zeros 512) a[0]!.2)
  if active.size != 9 then return false
  for v in active do
    if eval f (ell v) != 0 then return false
  for s in reps do
    let w := word 512 s
    let c := eval f (ell w)
    let rows := grid a 0 7 1 w
    if rows.size != 288 then return false
    for v in rows do
      if eval f (ell v) != c then return false
  return true

def test2 := decodeTest "4xxxxy 4xxxxyy 2xxxyyy 3xxxxyxy 1xxxxyyy 2xxxyxxy 1xxxyxyy 4xxxyyxy 2xxxyyyy 3xxyxyyy 2xyxyyyy 1xxxxyxxy 4xxxxyxyy 2xxxxyyxy 4xxxxyyyy 2xxxyxyxy 1xxxyxyyy 3xxxyyxxy 3xxxyyxyy 1xxxyyyxy 1xxyxyxyy 1xxyxyyyy 4xxyyxyyy 3xxyyyyxy 3xyxyxyyy 1xxxxyxxxy 3xxxxyxxyy 2xxxxyxyxy 3xxxxyxyyy 2xxxxyyxxy 1xxxxyyxyy 3xxxxyyyxy 4xxxyxxxyy 1xxxyxxyxy 1xxxyxxyyy 2xxxyxyxyy 1xxxyxyyxy 4xxxyxyyyy 1xxxyyxxyy 3xxxyyyxxy 2xxxyyyxyy 4xxyxyxyxy 2xxyxyxyyy 2xxyxyyxyy 1xxyxyyyxy 2xxyyxxyyy 1xxyyyxyyy 3xxyyyyxyy 3xyxyxyxyy 1xyxyxyyyy 4xyyyxyyyy 4xxxxyxxxyy 3xxxxyxxyxy 3xxxxyxxyyy 4xxxxyxyxxy 2xxxxyxyxyy 3xxxxyxyyxy 4xxxxyxyyyy 3xxxxyyxxyy 2xxxxyyxyxy 4xxxxyyyxxy 1xxxxyyyyxy 4xxxyxxxyxy 3xxxyxxxyyy 3xxxyxxyxxy 4xxxyxxyxyy 4xxxyxxyyxy 4xxxyxxyyyy 4xxxyxyxxyy 3xxxyxyxyxy 3xxxyxyyxxy 3xxxyxyyyxy 2xxxyyxxyxy 3xxxyyxyxxy 1xxxyyxyxyy 3xxxyyxyyxy 3xxxyyxyyyy 4xxxyyyxxyy 1xxxyyyxyxy 3xxxyyyxyyy 1xxxyyyyxxy 1xxxyyyyxyy 3xxyxxyxxyy 1xxyxxyxyyy 4xxyxxyyxyy 4xxyxyxxyyy 1xxyxyxyxyy 3xxyxyxyyxy 2xxyxyxyyyy 2xxyxyyxxyy 1xxyxyyxyxy 2xxyxyyyxyy 3xxyyxxyyyy 4xxyyxyxyyy 3xxyyxyyxyy 2xxyyxyyyxy 1xxyyyxyyyy 3xxyyyyxyxy 2xxyyyyxyyy 4xyxyxyxyyy 2xyxyyxyyyy 3xyxyyyyxyy 2xxxxyxxxyxy 3xxxxyxxxyyy 1xxxxyxxyxxy 2xxxxyxxyxyy 1xxxxyxxyyxy 4xxxxyxxyyyy 2xxxxyxyxxxy 4xxxxyxyxxyy 2xxxxyxyxyxy 4xxxxyxyxyyy 1xxxxyyxxxyy 2xxxxyyxxyxy 2xxxxyyxxyyy 3xxxxyyxyxxy 4xxxxyyxyyxy 3xxxxyyxyyyy 2xxxxyyyxxyy 1xxxxyyyxyxy 1xxxxyyyxyyy 3xxxxyyyyxxy 1xxxxyyyyxyy 4xxxyxxxyxyy 2xxxyxxxyyxy 4xxxyxxxyyyy 3xxxyxxyxxyy 4xxxyxxyxyyy 1xxxyxxyyxxy 1xxxyxxyyxyy 3xxxyxyxxyxy 3xxxyxyxxyyy 1xxxyxyxyxxy 3xxxyxyxyxyy 4xxxyxyxyyxy 1xxxyxyxyyyy 4xxxyxyyxxyy 2xxxyxyyxyxy 4xxxyxyyxyyy 4xxxyxyyyxxy 2xxxyxyyyxyy 3xxxyxyyyyxy 3xxxyyxxxyyy 4xxxyyxxyxxy 2xxxyyxxyxyy 3xxxyyxxyyyy 1xxxyyxyxxyy 1xxxyyxyxyxy 3xxxyyxyxyyy 3xxxyyxyyxxy 2xxxyyxyyxyy 4xxxyyxyyyxy 4xxxyyyxyxxy 4xxxyyyxyxyy 1xxxyyyxyyxy 4xxxyyyxyyyy 2xxxyyyyxxyy 4xxxyyyyxyxy 3xxxyyyyxyyy 2xxyxxyxxyxy 1xxyxxyxxyyy 4xxyxxyxyxyy 1xxyxxyxyyxy 3xxyxxyxyyyy 3xxyxxyyxxyy 3xxyxxyyxyxy 4xxyxxyyxyyy 4xxyxxyyyxyy 3xxyxyxxyxyy 3xxyxyxxyyyy 3xxyxyxyxxyy 1xxyxyxyxyyy 4xxyxyxyyxyy 1xxyxyxyyyxy 4xxyxyyxxyyy 1xxyxyyxyxyy 1xxyxyyyxxyy 3xxyyxxyyxyy 4xxyyxxyyyxy 3xxyyxyxxyyy 2xxyyxyxyxyy 3xxyyxyxyyyy 3xxyyxyyyxyy 2xxyyxyyyyxy 2xxyyyxxyyyy 1xxyyyxyxyyy 4xxyyyxyyxyy 2xxyyyyxyxyy 4xxyyyyxyyxy 2xxyyyyxyyyy 2xyxyxyxyyyy 3xyxyxyyxyyy 2xyxyyyxyyyy 4xyyxyyxyyyy 4xyyxyyyxyyy 3xxxxyxxxxyyy 1xxxxyxxxyxyy 4xxxxyxxyxxyy 3xxxxyxxyyxxy 1xxxxyxyxxyxy 3xxxxyxyxyyyy 2xxxxyxyyxxxy 4xxxxyxyyxyyy 2xxxxyxyyyxyy 3xxxxyxyyyyxy 1xxxxyyxxxyxy 4xxxxyyxxyxxy 3xxxxyyxxyyyy 2xxxxyyxyxxxy 3xxxxyyxyxyyy 4xxxxyyxyyyxy 1xxxxyyyxxyyy 2xxxxyyyxyxyy 3xxxxyyyyxxyy 1xxxxyyyyxyxy 2xxxyxxxyxxyy 4xxxyxxxyxyxy 3xxxyxxxyyxxy 2xxxyxxyxxxyy 2xxxyxxyxxyxy 4xxxyxxyxyxxy 2xxxyxxyyxyyy 2xxxyxxyyyxyy 4xxxyxxyyyyxy 4xxxyxyxxyxxy 3xxxyxyxxyyyy 1xxxyxyxyxyyy 4xxxyxyxyyxyy 2xxxyxyxyyyxy 4xxxyxyyxxyyy 2xxxyxyyxyxyy 1xxxyxyyxyyxy 1xxxyxyyyxxyy 3xxxyxyyyxyxy 2xxxyxyyyyxxy 3xxxyyxxxyyyy 2xxxyyxxyxyyy 1xxxyyxxyyxyy 3xxxyyxxyyyxy 4xxxyyxyxyxyy 3xxxyyxyxyyxy 1xxxyyxyyxxyy 1xxxyyxyyxyxy 4xxxyyxyyyxxy 3xxxyyyxxyxyy 2xxxyyyxxyyxy 3xxxyyyxyxxyy 4xxxyyyxyxyxy 2xxxyyyxyyxxy 4xxxyyyyxxyxy 2xxxyyyyxyxxy 2xxxyyyyxyyyy 2xxyxxyxxyyyy 2xxyxxyxyxyyy 4xxyxxyxyyxyy 2xxyxxyxyyyxy 1xxyxxyyxxyyy 4xxyxxyyxyxyy 2xxyxxyyxyyxy 2xxyxxyyyxxyy 1xxyxxyyyxyxy 2xxyxyxxyyyxy 3xxyxyxyxxyyy 3xxyxyxyxyxyy 3xxyxyxyxyyxy 1xxyxyxyyxxyy 1xxyxyxyyxyxy 3xxyxyyxxyyxy 3xxyxyyxyxxyy 4xxyxyyyxyyyy 1xxyyxxyyxyxy 3xxyyxyyxyyyy 3xxyyyxyyxyyy 3xxyyyxyyyyxy 2xxyyyyxyyxyy 1xxyyyyxyyyxy 1xyxyxyyxyyyy 2xyxyyxyyxyyy 1xyxyyyxyyxyy"
def test3 := decodeTest "3xxxxy 4xxxyy 1xxyyy 4xxxxyy 4xxxyyy 4xxxxyxy 2xxxxyyy 3xxxyxxy 3xxxyxyy 4xxxyyxy 2xxxyyyy 3xxyxyyy 4xxyyyxy 2xxyyyyy 3xxxxyxxy 2xxxxyyxy 2xxxxyyyy 3xxxyxxyy 2xxxyxyyy 3xxxyyxyy 1xxxyyyxy 1xxyxxyyy 1xxyxyyyy 4xxyyyxyy 3xxyyyyxy 3xxyyyyyy 4xyxyyyyy 1xxxxyxxyy 2xxxxyxyyy 1xxxxyyxxy 1xxxxyyxyy 4xxxxyyyxy 4xxxyxxxyy 2xxxyxxyxy 4xxxyxxyyy 1xxxyxyxyy 1xxxyxyyyy 4xxxyyxyxy 4xxxyyxyyy 1xxxyyyxxy 1xxxyyyxyy 3xxxyyyyyy 2xxyxxyxyy 4xxyxxyyyy 4xxyxyxyyy 2xxyxyyxyy 4xxyxyyyxy 2xxyxyyyyy 3xxyyyxyxy 1xxyyyxyyy 1xxyyyyxyy 2xxyyyyyxy 3xxyyyyyyy 4xyxyxyyyy 2xyxyyyyyy 3xyyxyyyyy 2xyyyyyyyy 3xxxxyxxxyy 1xxxxyxxyxy 3xxxxyxyxxy 4xxxxyxyxyy 1xxxxyxyyxy 1xxxxyxyyyy 4xxxxyyxxxy 2xxxxyyxxyy 4xxxxyyxyxy 2xxxxyyyxxy 1xxxxyyyxyy 2xxxxyyyyxy 4xxxxyyyyyy 3xxxyxxxyxy 4xxxyxxyxxy 3xxxyxxyxyy 4xxxyxyxyxy 4xxxyxyyxxy 4xxxyxyyxyy 4xxxyxyyyxy 1xxxyxyyyyy 3xxxyyxxyyy 1xxxyyxyxxy 2xxxyyxyxyy 1xxxyyxyyxy 4xxxyyxyyyy 3xxxyyyxxyy 3xxxyyyxyxy 3xxxyyyxyyy 3xxxyyyyxxy 1xxxyyyyyxy 1xxxyyyyyyy 4xxyxxyxxyy 2xxyxxyxyyy 4xxyxxyyyxy 1xxyxxyyyyy 3xxyxyxxyyy 3xxyxyxyxyy 1xxyxyxyyxy 3xxyxyyxxyy 2xxyxyyxyxy 1xxyxyyxyyy 3xxyxyyyxyy 1xxyxyyyyxy 4xxyxyyyyyy 3xxyyxxyyyy 1xxyyxyyxyy 2xxyyxyyyyy 1xxyyyxyyxy 1xxyyyxyyyy 1xxyyyyxyxy 3xxyyyyxyyy 4xxyyyyyxyy 1xxyyyyyyxy 4xxyyyyyyyy 1xyxyxyxyyy 3xyxyxyyyyy 3xyxyyxyyyy 4xyyxyyyyyy 2xxxxyxxxyxy 2xxxxyxxxyyy 1xxxxyxxyxxy 3xxxxyxxyyxy 2xxxxyxxyyyy 2xxxxyxyxxxy 4xxxxyxyxyxy 1xxxxyxyyxxy 3xxxxyxyyyxy 3xxxxyxyyyyy 3xxxxyyxxxyy 3xxxxyyxxyxy 3xxxxyyxxyyy 1xxxxyyxyxxy 3xxxxyyxyxyy 1xxxxyyxyyxy 4xxxxyyxyyyy 1xxxxyyyxxxy 4xxxxyyyxxyy 3xxxxyyyxyxy 4xxxxyyyxyyy 4xxxxyyyyxxy 3xxxxyyyyxyy 2xxxxyyyyyxy 3xxxxyyyyyyy 3xxxyxxxyxyy 1xxxyxxxyyxy 2xxxyxxxyyyy 1xxxyxxyxyxy 1xxxyxxyxyyy 4xxxyxxyyxxy 1xxxyxxyyxyy 2xxxyxxyyyxy 1xxxyxxyyyyy 4xxxyxyxxxyy 1xxxyxyxxyxy 2xxxyxyxxyyy 3xxxyxyxyxxy 3xxxyxyxyxyy 1xxxyxyxyyyy 1xxxyxyyxxyy 2xxxyxyyxyxy 3xxxyxyyxyyy 1xxxyxyyyxxy 4xxxyxyyyxyy 4xxxyxyyyyxy 4xxxyyxxxyyy 1xxxyyxxyxxy 3xxxyyxxyxyy 2xxxyyxxyyxy 2xxxyyxyxxyy 3xxxyyxyxyxy 3xxxyyxyxyyy 3xxxyyxyyxxy 2xxxyyxyyxyy 4xxxyyyxxyxy 2xxxyyyxxyyy 1xxxyyyxyxxy 3xxxyyyxyxyy 2xxxyyyxyyxy 3xxxyyyxyyyy 3xxxyyyyxyxy 4xxxyyyyxyyy 3xxxyyyyyxxy 2xxxyyyyyxyy 3xxxyyyyyyyy 2xxyxxyxxyxy 2xxyxxyxxyyy 2xxyxxyxyxyy 2xxyxxyxyyxy 4xxyxxyxyyyy 4xxyxxyyxxyy 2xxyxxyyxyxy 1xxyxxyyxyyy 3xxyxxyyyxyy 2xxyxxyyyyxy 3xxyxxyyyyyy 1xxyxyxxyxyy 3xxyxyxyxxyy 4xxyxyxyxyyy 4xxyxyxyyxyy 4xxyxyxyyyxy 3xxyxyxyyyyy 4xxyxyyxxyyy 3xxyxyyxyyxy 4xxyxyyxyyyy 1xxyxyyyxxyy 2xxyxyyyxyxy 3xxyxyyyxyyy 1xxyxyyyyxyy 4xxyxyyyyyxy 4xxyxyyyyyyy 3xxyyxxyyxyy 3xxyyxxyyyxy 1xxyyxxyyyyy 4xxyyxyxxyyy 1xxyyxyxyxyy 4xxyyxyxyyxy 3xxyyxyxyyyy 3xxyyxyyxyyy 1xxyyxyyyxyy 4xxyyxyyyyyy 4xxyyyxyxyxy 3xxyyyxyxyyy 4xxyyyxyyyxy 1xxyyyxyyyyy 1xxyyyyxyxyy 3xxyyyyxyyxy 3xxyyyyxyyyy 4xxyyyyyxyyy 2xxyyyyyyxyy 2xxyyyyyyyxy 4xyxyxyxyyyy 1xyxyxyyyxyy 1xyxyyxyyyyy 3xxxxyxxxxyyy 1xxxxyxxxyxyy 4xxxxyxxyxxyy 3xxxxyxxyxyyy 3xxxxyxxyyxxy 4xxxxyxxyyxyy 2xxxxyxxyyyxy 1xxxxyxyxxyxy 2xxxxyxyxxyyy 4xxxxyxyxyxyy 1xxxxyxyxyyxy 3xxxxyxyxyyyy 2xxxxyxyyxxxy 1xxxxyxyyxyxy 1xxxxyxyyxyyy 1xxxxyxyyyxxy 3xxxxyxyyyxyy 2xxxxyxyyyyxy 4xxxxyxyyyyyy 1xxxxyyxxxyxy 4xxxxyyxxyxxy 2xxxxyyxxyxyy 1xxxxyyxxyyxy 4xxxxyyxxyyyy 2xxxxyyxyxxxy 3xxxxyyxyxxyy 3xxxxyyxyxyxy 4xxxxyyxyxyyy 4xxxxyyxyyxxy 1xxxxyyxyyxyy 1xxxxyyxyyyxy 1xxxxyyxyyyyy 4xxxxyyyxxxyy 3xxxxyyyxxyxy 1xxxxyyyxxyyy 3xxxxyyyxyxxy 4xxxxyyyxyxyy 4xxxxyyyxyyyy 1xxxxyyyyxxxy 1xxxxyyyyxxyy 3xxxxyyyyxyxy 4xxxxyyyyxyyy 4xxxxyyyyyxyy 3xxxxyyyyyyxy 4xxxxyyyyyyyy 2xxxyxxxyxxyy 4xxxyxxxyxyxy 3xxxyxxxyyxxy 1xxxyxxxyyxyy 2xxxyxxyxxxyy 2xxxyxxyxxyxy 3xxxyxxyxxyyy 4xxxyxxyxyxxy 2xxxyxxyxyxyy 2xxxyxxyxyyxy 4xxxyxxyxyyyy 3xxxyxxyyxyxy 3xxxyxxyyxyyy 2xxxyxxyyyxxy 3xxxyxxyyyxyy 1xxxyxxyyyyxy 1xxxyxxyyyyyy 4xxxyxyxxxyyy 4xxxyxyxxyxxy 2xxxyxyxxyxyy 2xxxyxyxxyyxy 4xxxyxyxyxxyy 3xxxyxyxyxyyy 4xxxyxyxyyxxy 3xxxyxyxyyyxy 1xxxyxyxyyyyy 3xxxyxyyxxxyy 4xxxyxyyxxyxy 3xxxyxyyxxyyy 4xxxyxyyxyxxy 2xxxyxyyxyxyy 1xxxyxyyxyyyy 4xxxyxyyyxxyy 3xxxyxyyyyxxy 2xxxyxyyyyyxy 1xxxyxyyyyyyy 4xxxyyxxxyyyy 2xxxyyxxyxxyy 1xxxyyxxyxyxy 4xxxyyxxyyxxy 2xxxyyxxyyxyy 3xxxyyxxyyyxy 2xxxyyxxyyyyy 2xxxyyxyxxyxy 1xxxyyxyxyxxy 4xxxyyxyxyxyy 2xxxyyxyxyyxy 3xxxyyxyxyyyy 4xxxyyxyyxxyy 1xxxyyxyyxyyy 4xxxyyxyyyxxy 2xxxyyxyyyxyy 2xxxyyxyyyyyy 1xxxyyyxxyxxy 3xxxyyyxxyxyy 4xxxyyyxxyyxy 4xxxyyyxxyyyy 2xxxyyyxyxxyy 4xxxyyyxyxyxy 3xxxyyyxyxyyy 1xxxyyyxyyxyy 3xxxyyyxyyyyy 1xxxyyyyxxyxy 3xxxyyyyxxyyy 2xxxyyyyxyxxy 2xxxyyyyxyxyy 4xxxyyyyxyyxy 2xxxyyyyxyyyy 1xxxyyyyyxxyy 2xxxyyyyyxyxy 1xxxyyyyyxyyy 3xxxyyyyyyxxy 4xxxyyyyyyxyy 4xxyxxyxxyxyy 3xxyxxyxxyyxy 3xxyxxyxxyyyy 2xxyxxyxyxxyy 3xxyxxyxyxyxy 2xxyxxyxyxyyy 4xxyxxyxyyyxy 3xxyxxyxyyyyy 3xxyxxyyxxyxy 3xxyxxyyxyyxy 1xxyxxyyyxxyy 1xxyxxyyyxyyy 1xxyxxyyyyxyy 4xxyxyxxyyyxy 3xxyxyxxyyyyy 3xxyxyxyxxyyy 1xxyxyxyxyxyy 1xxyxyxyxyyxy 4xxyxyxyxyyyy 2xxyxyxyyxxyy 2xxyxyxyyxyxy 1xxyxyxyyxyyy 1xxyxyxyyyxyy 4xxyxyxyyyyxy 2xxyxyxyyyyyy 1xxyxyyxxyyxy 1xxyxyyxxyyyy 1xxyxyyxyxxyy 3xxyxyyxyyxyy 2xxyxyyxyyyyy 3xxyxyyyxyxyy 4xxyxyyyxyyyy 3xxyxyyyyxxyy 1xxyxyyyyyxyy 1xxyxyyyyyyxy 2xxyyxxyyxyxy 4xxyyxxyyxyyy 1xxyyxxyyyxyy 4xxyyxxyyyyxy 1xxyyxxyyyyyy 2xxyyxyxxyyyy 3xxyyxyxyxyyy 3xxyyxyxyyyxy 3xxyyxyyxxyyy 4xxyyxyyxyxyy 4xxyyxyyxyyxy 3xxyyxyyxyyyy 1xxyyxyyyxyxy 4xxyyxyyyxyyy 4xxyyxyyyyyxy 1xxyyyxxyyyxy 1xxyyyxxyyyyy 3xxyyyxyxyxyy 3xxyyyxyxyyxy 2xxyyyxyyxyxy 3xxyyyxyyxyyy 2xxyyyxyyyxyy 3xxyyyxyyyyxy 2xxyyyyxyyyxy 1xxyyyyyxyxyy 1xxyyyyyxyyxy 4xxyyyyyyxyxy 1xyxyxyyxyyyy 2xyxyyxyyxyyy 2xyxyyxyyyxyy"
def test4 := decodeTest "2xxxyy 2xxyyy 1xyyyy 3xxxxxy 1xxxxyy 4xxyyyy 1xxxxxyy 4xxxxyxy 2xxxyxxy 4xxxyyyy 4xxyxyyy 4xxyyyxy 3xxyyyyy 2xxxxxxxy 4xxxxxxyy 3xxxxxyxy 2xxxxyxxy 2xxxyyyyy 2xxyxyyyy 4xxyyyxyy 2xxyyyyxy 3xxyyyyyy 3xyxyxyyy 3xxxxxxxyy 1xxxxxyxxy 1xxxxyxxxy 4xxxyyyyyy 1xxyxyyyyy 2xxyyyxyyy 2xxyyyyxyy 1xxyyyyyxy 1xyxyyxyyy"

theorem first_orbit : test test2 ["x","xy","xY","y"] = true := by native_decide
theorem second_orbit : test test3 ["x","xy","xY","xyy"] = true := by native_decide
theorem without_horizontal : test test4 ["xy","xY","xyy","xYY"] = true := by native_decide

abbrev K := Fin 5
theorem translates : ∀ a b : K, a ≠ b → ∃ j : K,
    ((a+j=2 ∨ a+j=3) ∧ (b+j=2 ∨ b+j=3)) ∨
    ((a+j=0 ∨ a+j=2) ∧ (b+j=0 ∨ b+j=2)) := by native_decide

theorem two_site_moments : ∀ a b s t : K,
    a ≠ b → s+t=0 → a*s+b*t=0 → s=0 ∧ t=0 := by native_decide

theorem quartet_weights : ∀ a b c d : K,
    a+b+c+d=0 → a+2*b+3*c+4*d=0 → a+4*b+4*c+d=0 →
    b=2*a ∧ c=3*a ∧ d=4*a := by native_decide

theorem weighted_diagonal : ∀ u w : K, w ≠ 0 →
    3*(w*u)*(w*u)*w^3 - 3*(w*u) = w*(3*u*(u-1)) := by native_decide

end Burnside.FourDirections

end Burnside5
