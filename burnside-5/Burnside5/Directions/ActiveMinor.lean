-- Burnside5/Directions/ActiveMinor.lean
import Burnside5.Directions.CoreMagnus

namespace Burnside5

namespace Burnside.ActiveMinor
open Burnside.Product (Dense zeros sparse accumulate basis rightMul signedPow index)

abbrev K := Fin 5
def tab := basis 32

/-- The degree-four logarithm U + 2U² + 2U³ + U⁴ in characteristic five. -/
def coords (u : Dense) : List Int := Id.run do
  let v := sparse u
  let mut w := u
  let mut ell := u
  for k in [2,2,1] do
    w := accumulate (zeros 32) (sparse w) v 1
    ell := ell.zipWith (fun h z => h+k*z) w
  return ["xy","xxy","xyy","xxxy","xxyy","xyyy"].map fun s => ell[index s]! % 5

def test (b c d e f : K) : List Int := Id.run do
  let mut u := rightMul (zeros 32) tab[index "xy"]!
  for (s,k) in [("xxy",b),("xyy",c),("xxxy",d),("xxyy",e),("xyyy",f)] do
    u := rightMul u (signedPow 32 tab[index s]! (Int.ofNat k.val))
  return coords u

def rows (b c d e f : K) : List K :=
  (test b c d e f).map fun t => Fin.ofNat 5 t.toNat

theorem affine : ∀ b c d e f : K,
    rows b c d e f = [1,4+b,c,1+3*b+d,4*c+e,f] := by native_decide

structure Digits where
  b : K
  c : K
  d : K
  e : K
  f : K

def entry (i : Nat) (v : Digits) : K :=
  (rows v.b v.c v.d v.e v.f)[i]?.getD 0

def moment (g : Digits → K) : List (K × Digits) → K
  | [] => 0
  | (u,x)::l => u*g x + moment g l

theorem scalar (k : K) (g : Digits → K) (l : List (K × Digits)) :
    moment (fun x => k*g x) l = k * moment g l := by
  have eq : ∀ a b c d : K, a*(b*c)+b*d = b*(a*c+d) := by native_decide
  induction l with
  | nil => exact (show ∀ x : K, 0 = x * 0 by native_decide) k
  | cons p l ih =>
    obtain ⟨u,x⟩ := p
    rw [moment, moment, ih, eq]

theorem plus (g h : Digits → K) (l : List (K × Digits)) :
    moment (fun x => g x+h x) l = moment g l + moment h l := by
  have eq : ∀ a b c d e : K, a*(b+c)+(d+e) = a*b+d+(a*c+e) := by native_decide
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨u,x⟩ := p
    rw [moment, moment, moment, ih, eq]

theorem cancel (l : List (K × Digits))
    (h : ∀ i : Fin 6, moment (entry i.val) l = 0) :
    moment (fun _ => 1) l = 0 ∧ moment Digits.b l = 0 ∧ moment Digits.c l = 0 ∧
    moment Digits.d l = 0 ∧ moment Digits.e l = 0 ∧ moment Digits.f l = 0 := by
  have z0 := h 0
  have z1 := h 1
  have z2 := h 2
  have z3 := h 3
  have z4 := h 4
  have z5 := h 5
  have zero : ∀ a : K, 0 + a = a := by native_decide
  have E : ∀ i, entry i = fun x =>
      ([1,4+x.b,x.c,1+3*x.b+x.d,4*x.c+x.e,x.f] : List K)[i]?.getD 0 := by
    intro i
    funext x
    unfold entry
    rw [affine]
  rw [E] at z0 z1 z2 z3 z4 z5
  change moment (fun _ => 1) l = 0 at z0
  change moment (fun x => 4+x.b) l = 0 at z1
  change moment Digits.c l = 0 at z2
  change moment (fun x => 1+3*x.b+x.d) l = 0 at z3
  change moment (fun x => 4*x.c+x.e) l = 0 at z4
  change moment Digits.f l = 0 at z5
  have w : moment (fun _ => 4) l = 0 := by
    have q := scalar 4 (fun _ => 1) l
    rw [z0] at q
    exact q
  rw [plus (fun _ => 4) Digits.b, w, zero] at z1
  rw [plus (fun x => 1+3*x.b) Digits.d, plus (fun _ => 1) (fun x => 3*x.b), scalar 3 Digits.b, z0, z1, zero, show (3:K)*0=0 by decide, zero] at z3
  rw [plus (fun x => 4*x.c) Digits.e, scalar 4 Digits.c, z2, show (4:K)*0=0 by decide, zero] at z4
  exact ⟨z0, z1, z2, z3, z4, z5⟩

theorem pair (a b : K) (x y : Digits) (ha : a ≠ 0)
    (h : ∀ i : Fin 6, moment (entry i.val) [(a,x),(b,y)] = 0) :
    a + b = 0 ∧ x = y := by
  obtain ⟨m,hb,hc,hd,he,hf⟩ := cancel _ h
  have one : ∀ a b : K, a*1+(b*1+0)=0 → a+b=0 := by native_decide
  have eq : ∀ a b c d : K, a ≠ 0 → a+b=0 → a*c+(b*d+0)=0 → c=d := by native_decide
  have w := one a b m
  have B := eq a b x.b y.b ha w hb
  have C := eq a b x.c y.c ha w hc
  have D := eq a b x.d y.d ha w hd
  have E := eq a b x.e y.e ha w he
  have F := eq a b x.f y.f ha w hf
  refine ⟨w, ?_⟩
  cases x
  cases y
  simp_all

end Burnside.ActiveMinor

end Burnside5
