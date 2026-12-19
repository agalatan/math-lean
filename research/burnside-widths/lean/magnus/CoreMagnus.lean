-- CoreMagnus.lean
import Std
import Lean.Data.Json

/-! Independent integer verification of signed Lyndon lists.
The constant coefficient 1 is implicit. Codes are a leading 1 and one
bit per letter, 0 for X and 1 for Y. No finite-field reduction is used.
The native decision procedure is indicated explicitly in the theorem.
-/

namespace Burnside.Product

abbrev Dense := Array Int
structure Term where
  code : Nat
  stride : Nat
  coeff : Int
deriving Inhabited
abbrev Sparse := Array Term

def zeros (n : Nat) : Dense := Array.replicate n 0

def sparse (a : Dense) : Sparse := Id.run do
  let mut out := #[]
  for i in [2:a.size] do
    let c := a[i]!
    if c != 0 then out := out.push (Term.mk i (1 <<< i.log2) c)
  return out

/-- Add scale times the product of two positive-degree series to an accumulator. -/
def accumulate (a : Dense) (p q : Sparse) (scale : Int) : Dense := Id.run do
  let mut v := a
  let n := a.size
  for x in p do
    if x.code * 2 >= n then break
    for y in q do
      let k := (x.code-1)*y.stride + y.code
      if k >= n then break
      let z := v[k]! + scale*x.coeff*y.coeff
      v := v.set! k z
  return v

/-- Solve (1 + c) h = d, propagating each coefficient of h to longer words. -/
def leftDivide (d : Dense) (c : Sparse) : Dense := Id.run do
  let n := d.size
  let mut v := d
  for i in [2:n/2] do
    let b := v[i]!
    if b == 0 then continue
    let s := 1 <<< i.log2
    for x in c do
      let k := (x.code-1)*s + i
      if k >= n then break
      let z := v[k]! - x.coeff*b
      v := v.set! k z
  return v

/-- For U = 1 + c, V = 1 + d use [U,V] - 1 = U⁻¹ V⁻¹ (c d - d c). -/
def bracket (n : Nat) (c d : Sparse) : Sparse :=
  let v := accumulate (accumulate (zeros n) c d 1) d c (-1)
  sparse (leftDivide (leftDivide v d) c)

/-- The standard factorization uses the longest proper Lyndon suffix.
A proper suffix of length d-j must exceed the prefix of that length. -/
def basis (n : Nat) : Array Sparse := Id.run do
  let mut tab : Array Sparse := #[#[],#[],#[⟨2,2,1⟩],#[⟨3,2,1⟩]]
  for i in [4:n] do
    let d := i.log2
    let mut isLyn := true
    let mut a := 0
    let mut b := 0
    for j in [1:d] do
      let m := 1 <<< (d-j)
      let s := m + i % m
      if (i >>> j) >= s then
        isLyn := false
        break
      if b == 0 && !tab[s]!.isEmpty then
        a := i >>> (d-j)
        b := s
    if isLyn then
      let w := bracket n tab[a]! tab[b]!
      tab := tab.push w
    else tab := tab.push #[]
  return tab

/-- Right multiplication by (1 + q) in decreasing order of input degree. -/
def rightMul (a : Dense) (q : Sparse) : Dense := Id.run do
  if q.isEmpty then return a
  let mut v := a
  let n := a.size
  let stop := n / q[0]!.stride
  for h in [1:stop-1] do
    let i := stop - h
    let c := v[i]!
    if c == 0 then continue
    for y in q do
      let k := (i-1)*y.stride + y.code
      if k >= n then break
      let z := v[k]! + c*y.coeff
      v := v.set! k z
  for y in q do
    let z := v[y.code]! + y.coeff
    v := v.set! y.code z
  return v

/-- Binomial expansion (1 + q)^s - 1 for arbitrary signed s. -/
def signedPow (n : Nat) (q : Sparse) (s : Int) : Sparse := Id.run do
  if s == 1 then return q
  if q.isEmpty || s == 0 then return #[]
  if q[0]!.stride * q[0]!.stride >= n then
    return q.map fun t => { t with coeff := s*t.coeff }
  let mut v := zeros n
  let mut p := q
  let mut b := s
  for j in [1:n.log2] do
    for t in p do
      let z := v[t.code]! + b*t.coeff
      v := v.set! t.code z
    b := (b*(s-Int.ofNat j)) / (Int.ofNat j+1)
    if b == 0 then break
    if p.isEmpty || p[0]!.stride*q[0]!.stride >= n then break
    p := sparse (accumulate (zeros n) p q 1)
  return sparse v

def index (s : String) : Nat :=
  s.toList.foldl (fun i a => i*2 + (if a == 'x' then 0 else 1)) 1

abbrev Root := List (Nat × Int)

def decode (s : String) : List Root :=
  (s.splitOn "|").map fun r =>
    (r.splitOn " ").map fun token =>
      let parts := token.splitOn ":"
      (index parts[0]!, parts[1]!.toInt!)

def product (n : Nat) (rows : List Root) : Dense := Id.run do
  let t := basis n
  let mut v := zeros n
  for r in rows do
    let mut u := zeros n
    for (i,s) in r do
      u := rightMul u (signedPow n t[i]! s)
    let w := sparse u
    for _ in [0:5] do v := rightMul v w
  return v

def word (n : Nat) (s : String) : Dense := Id.run do
  let mut v := zeros n
  for c in s.toList do
    let q : Sparse := #[⟨if c.toLower == 'x' then 2 else 3, 2, 1⟩]
    v := rightMul v (signedPow n q (if c.isUpper then -1 else 1))
  return v

def target := "YxyxYXyxYxyXYXyXXYxyxYXyxYxyXYXyxYxyxYXyXXYxyXYXyx"



end Burnside.Product
