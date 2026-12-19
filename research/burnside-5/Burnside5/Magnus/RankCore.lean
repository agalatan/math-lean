-- Burnside5/Magnus/RankCore.lean
import Std

namespace Burnside5

namespace Burnside.Rank

-- Fifteen base-16 digits, each in {0,...,4}. A digitwise sum is at most 8.
-- After adding 3 per digit, the high bit flags exactly the sums at least 5.
@[inline] def plus (x y : UInt64) : UInt64 :=
  let s := x+y
  s - (5 : UInt64) * (((s + 0x333333333333333) &&& 0x888888888888888) >>> 3)

def minus (x : UInt64) : UInt64 := plus (0x555555555555555 - x) 0

def pack (v : Array Nat) (i : Nat) : UInt64 := Id.run do
  let mut w : UInt64 := 0
  for k in [0:15] do
    w := w * 16 + (v[i+k]!).toUInt64
  return w

-- Input contains w followed by six tensors of size 15 by 4 by 4,
-- then the four claimed correction vectors.
def test (s equations : String) : Bool := Id.run do
  let v := (s.trimAscii.toString.toList.map fun c => c.toNat - 48).toArray
  if v.size != 1515 || !v.all (· < 5) then return false
  let target := minus (pack v 0)
  let mut images : Std.HashSet UInt64 := {}
  for i in [0:6] do
    for j in [0:625] do
      let x := #[j%5,j/5%5,j/25%5,j/125]
      let mut a : UInt64 := 0
      for k in [0:15] do
        let mut r := 0
        for h in [0:4] do
          for g in [0:4] do
            r := r + x[h]! * x[g]! * v[15 + i*240 + k*16 + h*4 + g]!
        a := a * 16 + (r%5).toUInt64
      images := (images.insert a).insert (plus a a)
  if images.size != 3601 || !images.contains 0 then return false
  -- The eight extra affine tests in the integral minimum argument.
  let a := (equations.trimAscii.toString.toList.map fun c => c.toNat - 48).toArray
  if a.size != 128 || !a.all (· < 5) then return false
  for x in images do
    let mut rejected := false
    for i in [0:8] do
      let mut sum := a[16*i+15]!
      let mut z := x.toNat
      for j in [0:15] do
        sum := sum + a[16*i+14-j]! * (z%16)
        z := z/16
      if sum%5 != 0 then
        rejected := true
        break
    if !rejected then return false
  let mut witness : UInt64 := 0
  for i in [0:4] do
    let x := pack v (1455 + 15*i)
    if !images.contains x then return false
    witness := plus witness x
  if witness != target then return false
  let mut goals : Std.HashSet UInt64 := {}
  let t := images.toArray
  for x in t do goals := goals.insert (plus target (minus x))
  for x in t do
    for y in t do
      if goals.contains (plus x y) then return false
  return true

end Burnside.Rank

end Burnside5
