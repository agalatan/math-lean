-- Burnside5/Directions/ChargeAudit.lean
import Burnside5.Directions.CoreMagnus

namespace Burnside5

namespace Burnside.ChargeAudit
open Burnside.Product

/- Integral Magnus expansions through weight nine. The first coefficient in
   the charge is divided by five before any modular reduction. -/
def cutoff := 1024

def pairWord (r s : Nat) : Nat := ((2 * (2^r) + 1) * (2^s)) * 2 + 1

def h (a : Dense) (i j : Nat) : Int :=
  a[pairWord (i-1) j]! - a[pairWord i (j-1)]!

def hasCharge (a : Dense) (expected : Int) : Bool := Id.run do
  let c := h a 3 1
  if c % 5 != 0 then return false
  let mut q := c / 5
  let weights : Array Int := #[1,2,2,1]
  for r in [1:5] do
    q := q - weights[r-1]! * (h a (8-r) 1 + h a 3 (6-r))
  return q % 5 == expected % 5

def lifts : Array (Nat × Sparse) := Id.run do
  let tab := basis cutoff
  let mut out := #[]
  for d in [2:6] do
    for i in [2^d:2^(d+1)] do
      if !tab[i]!.isEmpty then out := out.push (d,tab[i]!)
  out := out.push (5,signedPow cutoff tab[2]! 5)
  out := out.push (5,signedPow cutoff tab[3]! 5)
  return out

structure Node where
  root : Dense
  digits : Array Int

def grid (L : Array (Nat × Sparse)) (start budget : Nat) (N : Node) : Array Node := Id.run do
  let mut out := #[N]
  for _hk : j in [start:L.size] do
    let (d,l) := L[j]!
    if d > budget + 1 then break
    let mut v := N.root
    for e in [1:5] do
      if e*(d-1) > budget then break
      v := rightMul v l
      let z := N.digits.set! j (Int.ofNat e)
      out := out ++ grid L (j+1) (budget-e*(d-1)) ⟨v,z⟩
  return out
termination_by L.size - start
decreasing_by
  have low : start ≤ j := _hk.1
  have high : j < L.size := _hk.2.1
  omega

def vertical (t : Array Int) : Int :=
  let a := t[0]!
  let b := t[1]!
  let c := t[2]!
  let d := t[3]!
  let h₅ := t[7]!
  let i₅ := t[8]!
  3*a + 4*b + 3*c + 2*a*b + d + 2*h₅ + i₅

def check : Bool := Id.run do
  let L := lifts
  if L.size != 14 then return false
  for s in ["x", "xy", "xY", "y", "xyy", "xYY"] do
    let rows := grid L 0 4 ⟨word cutoff s, Array.replicate L.size 0⟩
    if rows.size != 28 then return false
    for R in rows do
      let expected := if s == "y" then vertical R.digits else 0
      let power := signedPow cutoff (sparse R.root) 5
      let A := rightMul (zeros cutoff) power
      if !hasCharge A expected then return false
  return true

theorem target_charge : hasCharge (word cutoff target) 1 = true := by native_decide
theorem six_grids : check = true := by native_decide

end Burnside.ChargeAudit

end Burnside5
