-- Burnside5/Magnus/LogPair.lean
import Std

namespace Burnside5

/-! Two universal identities in the ring of binary series over F5
modulo words of length five. -/
namespace Burnside.LogPair
abbrev Poly := Array Nat
def one : Poly := (Array.replicate 32 0).set! 1 1
def u := one.set! 2 1
def v := one.set! 3 1
def add (x y : Poly) : Poly :=
  (Array.range 32).map fun i => (x[i]! + y[i]!) % 5
def mul (x y : Poly) : Poly := Id.run do
  let mut z := Array.replicate 32 0
  for i in [1:32] do
    for j in [1:32] do
      let k := (i-1) * 2^j.log2 + j
      if k < 32 then z := z.set! k ((z[k]! + x[i]! * y[j]!) % 5)
  return z
def pow (x : Poly) (k : Nat) := (List.range k).foldl (fun r _ => mul r x) one
def inv (x : Poly) := pow x 4
def comm (x y : Poly) := mul (inv (mul y x)) (mul x y)
def conj (x g : Poly) := mul (mul (inv g) x) g
def log (x : Poly) : Poly :=
  let a := x.set! 1 0
  let b := mul a a
  let d := mul a b
  add (add (add a (add b b)) (add d d)) (mul b b)

def c := comm u v
def d := comm u c
def e := comm v c

def h := mul (mul (pow v 3) (pow c 3)) (mul (pow d 4) (pow e 2))
def k := pow c 4
def r := mul (mul (pow v 2) (pow c 2)) (mul d (pow e 2))
def s := mul c (pow e 3)

theorem forward : log (mul u v) = add (log (conj u h)) (log (conj v k)) := by
  native_decide
theorem backward : add (log u) (log v) = log (mul (conj u r) (conj v s)) := by
  native_decide

section Abstract
variable {G V : Type}
structure Laws (G V : Type) where
  id : G
  prod : G → G → G
  act : G → G → G
  ell : G → V
  zero : V
  plus : V → V → V
  log_id : ell id = zero
  fix_id : ∀ g, act id g = id
  dist : ∀ x y g, act (prod x y) g = prod (act x g) (act y g)
  split : ∀ x y, ∃ h k, ell (prod x y) = plus (ell (act x h)) (ell (act y k))
  join : ∀ x y, ∃ r s, plus (ell x) (ell y) = ell (prod (act x r) (act y s))

variable (L : Laws G V)
def Stable (S : G → Prop) : Prop := ∀ x g, S x → S (L.act x g)
def Products : List (G → Prop) → G → Prop
  | [], z => z = L.id
  | S :: t, z => ∃ x y, S x ∧ Products t y ∧ z = L.prod x y
def Sums : List (G → Prop) → V → Prop
  | [], z => z = L.zero
  | S :: t, z => ∃ x w, S x ∧ Sums t w ∧ z = L.plus (L.ell x) w
theorem stableProducts (t : List (G → Prop)) (ht : ∀ S ∈ t, Stable L S) :
    Stable L (Products L t) := by
  induction t with
  | nil =>
    intro x g hx
    simp [Products] at hx
    simp [Products, hx, L.fix_id]
  | cons S t ih =>
    intro x g hx
    obtain ⟨a,b,ha,hb,rfl⟩ := hx
    exact ⟨_,_,ht S (by simp) a g ha,ih (fun T h => ht T (by simp [h])) b g hb,L.dist a b g⟩

theorem image_eq_sums (t : List (G → Prop)) (ht : ∀ S ∈ t, Stable L S) (z : V) :
    (∃ x, Products L t x ∧ z = L.ell x) ↔ Sums L t z := by
  induction t generalizing z with
  | nil => simp [Products,Sums,L.log_id]
  | cons S t ih =>
    have hS := ht S (by simp)
    have hT : ∀ T ∈ t, Stable L T := fun T h => ht T (by simp [h])
    have st := stableProducts L t hT
    constructor
    · rintro ⟨x,⟨a,b,ha,hb,rfl⟩,rfl⟩
      obtain ⟨i,j,h⟩ := L.split a b
      exact ⟨_,_,hS a i ha,(ih hT _).mp ⟨_,st b j hb,rfl⟩,h⟩
    · rintro ⟨a,w,ha,hw,rfl⟩
      obtain ⟨b,hb,rfl⟩ := (ih hT _).mpr hw
      obtain ⟨i,j,h⟩ := L.join a b
      exact ⟨_,⟨_,_,hS a i ha,st b j hb,rfl⟩,h⟩
end Abstract
end Burnside.LogPair

end Burnside5
