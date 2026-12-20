import FiveCommutators

/-! Literal free-group products for two pentagon words. The new lists were
shortened from the two rows in code/descent/PentagonRoots.txt. -/
namespace ShortPentagon
open J1Half J1Half.Letter
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000

variable {G : Type*} [Group G]

theorem reduce_eq (x y : G) (rs : List Word) (s : Word) :
    eval x y (reduce rs s) = J1Half.product x y rs * eval x y s := by
  induction rs with
  | nil => simp [reduce, J1Half.product]
  | cons r rs ih =>
    change eval x y (five r (reduce rs s)) = _
    rw [eval_five, ih]
    simp [J1Half.product, mul_assoc]

def two : Word := [a,b,A,A,B,B,a,a,b,A,B,B,A,B,B,a,b,b,a,b,A,b,A,B,B,a,B,a,b,A,B,A,B,B,a,b,a,b,A,b,b,A,B,B,a,B,B]
def twoRoots : List Word := [
  [a,b,A,A,B,B,a,a,b,A,B,B,A,B,B,a,b,b,a,b,A,b,a,B,A,B,B,A,b,b,a,b,b,a,B,A,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,a,b,A,B,B,A,B,B,a,b,b,a,b,A,B,B,A,b,b,a,b,b,a,B,A,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,a,b,A,B,B,A,B,B,a,b,b,a,B,B,B,B,A,A,B,B,A,b,b,a,b,b,a,B,A,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,a,b,A,B,B,A,B,a,b,b,a,B,A,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,a,b,A,B,B,A,b,b,b,a,B,a,b,b,a,B,A,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,a,b,A,B,B,A,b,b,a,b,b,a,B,A,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,a,b,A,B,B,A,B,a,b,b,a,B,A,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,a,b,A,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,a,B,B,B,B,A,B,B,A,B,B,B,B,A,B,B,A,B,B,A,B,B,a,b,b,A,A,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,b,a,a,B,A],
  [a,b,A,A,B,B,B,A],
  [a,b,A],
  [a,B,B,a,a,b,b,a,a,b,b,A,B,B,A,A,b,b,A],
  [a,B,B,a,a,b,b,a,b,b,a,b,b,a,b,b,b,b,a,B,B,A,B,B,A,B,B,A,B,B,A,B,B,B,B,A,B,B,A,B,B,A,B,B,A,A,b,b,A],
  [a,B,B,a,a,b,b,a,b,b,a,b,b,a,b,b,b,b,A,b,b,A],
  [a,B,B,a,B,B,B,B,A,b,b,A,b,b,A],
  [a,B,B],
  [b,b,A,b,b,A,A,B,B,A,B,B,A,B,B,A,B,B,a,a,B,B,a,B,B],
  [b,b,A,b,b,A,A,b,b,a,b,b,a,b,b,a,b,b,b,b,a,b,b,a,b,b,a,b,b,b,b,a,b,b,a,b,b,a,b,b,A,B,B,a,a,B,B,a,B,B],
  [b,b,A,b,b,A,A,b,b,a,a,a,B,B,a,B,B],
  [b,b,A,b,b,A,B,B,a,B,B],
  [b,b,A,b,b,a,a,B,B,A,B,B,A,B,B,A,B,B,A,A,B,B,a,B,B],
  [b,b,A,b,b,a,a,b,b,a,b,b,a,b,b,a,b,b,b,b,A,B,B,a,B,B],
  [b,b,A,b,b,a,B,B,A,B,B,a,B,B],
  [b,b,A,b,b,a,b,A,B,B,a,B,B],
  [b,b,A,b,b,a,b,A,B,B,B,A,B,B,a,B,B],
  [b,b,A,b,b,a,b,A,B,B,a,B,B],
  [b,b,A,b,b,a,B,B,a,B,B,A,A,b,b,A,B,B,a,B,B],
  [b,b,A,b,b,a,B,B,a,a,B,B,A,B,B,A,B,B,A,B,B,A,B,B,a,b,b,A,A,b,b,A,B,B,a,B,B],
  [b,b,A,b,b,a,B,B,a,a,B,B,A,b,b,A,b,b,A,B,B,a,B,B],
  [b,b,A,b,b,a,B,B,a,B,B,a,b,b,A,B,B,a,b,b,b,b,a,b,b,b,b,a,B,B,A,b,b,A,b,b,A,B,B,a,B,B],
  [b,b,A,b,b,a,B,B,a,b,A,b,b,A,B,B,a,B,B],
  [b,b,A,b,b,a,B,B,a,B,B,A,b,b,A,B,B,a,B,B],
  [b,b,A,b,b,a,B,B,a,b,b,b,a,b,A,b,b,A,B,B,a,B,B],
  [b,b,A,b,b,a,B,B,a,B,A,b,a,b,A,b,b,A,B,B,a,B,B],
  [b,b,A,b,b,a,B,B,a,B,A,B,B,a,b,A,b,b,A,B,B,a,B,B],
  [b,b,A,b,b,a,B,B,a,B,A,b,A,B,B,B,B,A,B,B,B,B,A,B,B,B,a,b,A,b,b,A,B,B,a,B,B],
  [b,b,A,b,b,a,B,B,a,B,A,b,b,b,a,b,a,b,A,b,b,A,B,B,a,B,B],
  [b,b,A,b,b,a,B,B,a,B,A,B,A,B,B,B,B,A,B,B,a,b,b,b,b,b,b,a,b,b,b,b,a,b,a,b,A,b,b,A,B,B,a,B,B],
  [b,b,A,b,b,a,B,B,a,B,A,B,A,B,B,B,B,A,B,B,a,b,a,b,A,b,b,A,B,B,a,B,B],
  [b,b,A,b,b,a,B,B,a,B,A,B,A,b,b,a,B,A,B,B,a,b,a,b,A,b,b,A,B,B,a,B,B],
  [b,b,A,b,b,a,B,B,a,B,A,B,A,b,b,a,b,b,A,B,B,a,b,a,b,A,b,b,A,B,B,a,B,B],
  [b,b,A,b,b,a,B,B,a,B,A,B,A,b,b,a,b,a,b,A,B,A,B,B,a,b,a,b,A,b,b,A,B,B,a,B,B],
  [b,b,A,b,b,a,B,B,a,B,A,B,A,b,b,a,b,a,b,a,b,b,b,b,a,b,A,B,A,B,B,a,b,a,b,A,b,b,A,B,B,a,B,B],
  [b,b,A,b,b,a,B,B,a,B,A,B,A,b,b,a,b,a,B,A,B,a,b,A,B,A,B,B,a,b,a,b,A,b,b,A,B,B,a,B,B],
  [b,b,A,b,b,a,B,B],
  [b,b,A,B,a,B,B],
  [b,b,A,B,a,B,B],
  [b,b],
  [B],
  [B]]

theorem twoSize : twoRoots.length = 51 := by decide +kernel

theorem twoProduct (x y : G) :
    eval x y two = J1Half.product x y twoRoots := by
  have E : reduce twoRoots [] = two := by decide +kernel
  rw [← E, reduce_eq, eval_nil, mul_one]

theorem twoLaw (x y : G) (h : ∀ g : G, g ^ 5 = 1) : eval x y two = 1 := by
  rw [twoProduct]
  suffices ∀ rs : List Word, J1Half.product x y rs = 1 from this _
  intro rs
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change eval x y r ^ 5 * J1Half.product x y rs = 1
    rw [h, ih, one_mul]

#print axioms twoProduct
#print axioms twoLaw

def four : Word := [a,b,A,A,B,B,a,b,b,a,b,A,B,B,A,B,B,a,B,a,b,A,b,A,B,B,a,b,a,b,A,B,A,B,B,a,B,B,a,b,A,b,b,A,B,B,a]
def fourRoots : List Word := [
  [a,b,A,A,B,B,a,b,b,a,b,A,B,B,A,B,B,a,B,a,b,A,b,a,b,a,b,a,b,a,a,B,A,b,A,b,b,a,b,b,a,B,A,B,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,b,a,b,A,B,B,A,B,B,a,B,a,b,A,A,B,A,B,a,B,A,b,A,b,b,a,b,b,a,B,A,B,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,b,a,b,A,B,B,A,B,B,a,B,a,b,b,a,b,a,B,A,b,A,b,b,a,b,b,a,B,A,B,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,b,a,b,A,B,B,A,B,B,a,B,a,b,A,B,B,A,b,A,b,b,a,b,b,a,B,A,B,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,b,a,b,A,B,B,A,B,B,a,B,a,b,b,A,b,b,a,b,b,a,B,A,B,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,b,a,b,A,B,B,A,B,B,a,B,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,b,A,b,b,a,b,b,a,B,A,B,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,b,a,b,A,B,B,A,B,B,a,B,a,b,a,b,a,b,a,b,a,b,a,b,A,b,b,a,b,b,a,B,A,B,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,b,a,b,A,B,B,A,B,B,a,B,A,B,A,B,A,B,A,A,b,b,a,b,b,a,B,A,B,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,b,a,b,A,B,B,A,B,B,a,a,b,a,b,A,b,b,a,b,b,a,B,A,B,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,b,a,b,A,B,B,A,B,B,a,a,b,a,b,a,b,a,b,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,b,b,a,b,b,a,B,A,B,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,b,a,b,A,B,B,A,B,B,B,A,B,A,b,b,a,b,b,a,B,A,B,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,b,a,b,A,B,B,A,B,B,a,b,a,b,a,b,a,b,a,b,a,b,b,a,b,b,a,B,A,B,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,b,a,b,A,B,B,A,B,B,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,b,b,a,b,b,a,B,A,B,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,b,a,b,A,B,B,A,B,B,a,b,a,b,a,b,a,b,a,b,a,b,b,a,b,b,a,B,A,B,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,b,a,b,A,B,B,A,B,B,a,b,b,b,a,b,b,a,B,A,B,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,b,a,b,A,B,B,A,B,B,A,B,A,B,A,B,A,b,a,b,b,a,B,A,B,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,b,a,b,A,B,B,A,B,a,b,a,b,b,a,b,b,a,B,A,B,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,b,a,b,A,B,B,A,b,a,B,A,B,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,b,a,b,A,B,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,b,a,B,A,B,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,b,a,b,A,B,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,b,a,B,A,B,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,b,a,b,A,B,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,A,B,A,B,A,B,A,b,a,B,A,B,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,b,a,b,A,B,a,b,a,b,a,b,a,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,a,b,a,b,b,a,B,A,B,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,b,a,b,A,B,B,A,B,A,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,b,a,B,A,B,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,b,a,b,A,B,a,b,a,b,a,b,a,a,b,a,b,b,a,B,A,B,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,b,a,b,A,B,B,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,b,b,a,B,A,B,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,b,a,b,A,B,B,A,B,A,b,a,B,A,B,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,b,a,b,A,B,a,b,a,b,a,b,a,b,a,b,a,b,a,B,A,B,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,b,a,b,A,B,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,A,B,A,B,A,B,A,B,A,B,A,b,a,B,A,B,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,b,a,b,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,B,A,B,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,b,a,b,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,B,A,B,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,b,a,b,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,a,b,a,b,a,b,a,b,a,b,a,B,A,B,B,A,B,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,b,a,b,b,a,b,A,B,A,B,A,B,A,B,A,B,A,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,B,A,B,B,A,B,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,b,a,b,b,a,b,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,B,A,B,B,A,B,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,b,a,b,A,B,B,A,B,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,b,a,b,b,a,b,a,b,a,b,a,B,A,B,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,b,a,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,A,B,A,B,A,B,A,A,B,A,B,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,b,a,b,a,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,A,B,a,B,A],
  [a,b,A,b,a,a,B,A],
  [a,b,A,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,b,b,a,a,B,A],
  [a,b,A,A,B,B,B,A,B,A,B,A,B,A,A,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,B,A,B,A,B,A,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,a,b,a,b,a,b,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,b,a,b,a,b,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,B,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,B,A,B,A,B,A,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,a,b,a,b,a,b,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,b,a,b,a,b,a,b,a,b,a,b,a,b,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,B,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,B,A,B,A,B,A,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,a,b,a,b,a,b,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,b,a,b,a,b,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,B,A,B,A,B,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,B,A,B,A,B,A,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,a,b,a,b,a,b,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,b,a,b,a,b,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,B,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,B,A,B,A,B,A,B,A,b,b,a,a,B,A],
  [a,b,A,A,B,B,a,b,a,b,a,b,a,b,a,b,a,b,b,a,a,B,A],
  [a,b,A,A,B,B,A,B,A,B,A,B,A,b,a,a,B,A],
  [a,b,A,A,B,a,b,a,b,b,a,a,B,A],
  [a,b,A,A,B,a,B,A],
  [a,b,A,b,a,b,a,b,a,b,a,a,b,a,a,B,A],
  [a,b,b,a,b,a,B,A],
  [a,b,A,B,B,A],
  [a,b],
  [B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A],
  [a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A],
  [b,a],
  [A,B,A,B],
  [b,a,b,a,b,a,b,a,b,a,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,a],
  [A,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,a],
  [A,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B],
  [b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a],
  [A,b,a,b,a,a],
  [A,A,B,A,B,A,B,A,B,a],
  [A,b,a,b,a,b,a,b,a,b,a,b,a,B,a],
  [A,b,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,A,B,A,B,A,B,A,B,A,B,A,B,a],
  [A,b,a,b,a,b,a,b,a,b,a,b,a,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,B,a],
  [A,b,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,B,a],
  [A,b,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,B,a],
  [A,b,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,B,a],
  [A,b,A,B,B,a],
  [A,b,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,B,a],
  [A,b,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,B,a],
  [A,b,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,B,a],
  [A,b,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,b,a,b,a,b,a,B,a],
  [A,b,A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,b,a,b,a,b,a,B,a],
  [A,b,A,B,A,B,A,B,a,b,a,b,a,b,a,b,a,b,a,b,a,b,a,b,a,B,a],
  [A,b,A,B,A,B,A,B,A,B,B,a],
  [A,b,b,a,b,a,b,a,b,a,b,a,b,a,b,a,b,a,b,a,b,a,b,a,b,A,B,B,a],
  [A,b,b,a,B,A,B,A,A,B,B,a],
  [A,b,b,a,B,B,A,B,A,b,A,B,B,a],
  [A,b,b,a,B,B,a,b,a,b,b,b,A,B,B,a],
  [A,b,b,a,B,B,B,A,B,A,B,A,B,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,B,B,A,B,A,B,A,B,A,b,b,b,A,B,B,a],
  [A,b,b,a,B,B,B,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,b,a,b,a,b,a,b,a,a,b,b,b,A,B,B,a],
  [A,b,b,a,B,B,B,A,B,A,B,A,B,A,B,A,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,A,B,A,B,A,B,A,B,A,B,A,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,a,b,a,b,a,b,a,b,a,b,a,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,a,b,a,b,a,b,a,b,a,b,a,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,a,b,a,b,a,b,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,B,A,B,A,B,A,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,a,b,a,b,a,b,A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,a,b,a,b,a,b,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,B,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,b,a,b,a,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,b,b,a,b,a,B,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,b,b,b,a,b,a,b,a,b,a,B,B,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,b,b,A,B,A,B,B,B,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,b,b,b,b,a,b,a,b,a,b,a,B,B,B,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,b,b,b,a,B,B,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,b,b,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,B,B,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,b,b,A,B,A,B,A,B,A,B,A,A,B,B,B,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,b,b,b,a,b,a,b,a,b,a,b,a,a,B,B,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,b,b,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,b,a,b,a,b,a,b,a,a,B,B,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,b,b,A,A,B,A,B,A,B,A,B,a,B,B,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,b,b,A,b,a,b,a,a,B,B,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,b,b,A,b,A,B,B,a,B,B,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,b,b,A,b,A,A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,A,B,A,B,A,B,A,B,A,B,A,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,b,a,b,a,b,a,b,a,a,B,a,B,B,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,b,b,A,b,A,A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,a,b,a,b,a,b,a,b,a,b,a,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,A,B,A,B,A,B,A,B,A,B,A,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,b,a,b,a,b,a,b,a,a,B,a,B,B,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,b,b,A,b,A,A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,a,b,a,b,a,b,a,b,a,b,a,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,A,B,A,B,A,B,A,B,A,B,A,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,b,a,b,a,b,a,b,a,a,B,a,B,B,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,b,b,A,b,A,A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,b,a,b,a,b,a,b,a,a,B,a,B,B,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,b,b,A,b,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,B,a,B,B,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,b,b,A,b,b,a,b,a,b,a,b,a,b,a,a,B,a,B,B,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,b,b,A,b,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,B,a,B,B,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,b,b,A,b,A,B,B,a,B,B,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,b,b,A,b,A,B,A,B,A,B,A,A,B,A,B,B,a,B,B,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,b,b,A,b,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,B,a,B,B,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,b,b,A,b,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,B,a,B,B,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,b,b,A,b,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,A,B,A,B,B,a,B,B,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,b,b,A,b,b,a,b,a,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,A,B,A,B,B,a,B,B,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,b,b,A,b,b,a,b,a,B,A,B,A,A,B,A,B,B,a,B,B,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,b,b,A,b,b,a,b,a,a,b,A,B,A,B,B,a,B,B,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,b,b,A,b,b,a,b,a,a,b,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,A,B,A,A,B,A,B,A,B,A,B,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,A,B,A,B,B,a,B,B,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,b,b,A,b,b,a,b,a,B,A,B,A,B,A,A,B,A,B,A,A,B,A,B,B,a,B,B,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,b,b,A,b,b,a,b,a,a,b,a,b,a,a,b,a,b,a,b,a,b,A,B,A,B,A,A,B,A,B,B,a,B,B,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,b,b,A,b,b,a,b,a,a,b,a,b,a,B,A,B,A,A,B,A,B,A,A,B,A,B,B,a,B,B,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,b,b,A,b,b,a,b,a,a,b,a,b,a,B,a,b,a,b,a,b,a,b,a,b,a,a,b,a,b,a,b,a,b,a,b,a,b,A,B,A,B,A,A,B,A,B,B,a,B,B,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,b,b,A,b,b,a,b,a,a,b,a,b,a,B,A,B,A,B,A,B,A,B,A,B,A,b,A,B,A,B,A,A,B,A,B,B,a,B,B,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,b,b,A,b,b,a,b,a,a,b,a,b,a,B,B,A,B,A,b,A,B,A,B,A,A,B,A,B,B,a,B,B,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,b,b,A,b,b,a,b,a,a,b,a,b,a,B,a,b,a,b,a,b,a,b,b,A,B,A,B,A,A,B,A,B,B,a,B,B,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,b,b,A,b,b,a,b,a,a,b,A,B,A,B,B,a,B,B,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,b,b,A,b,b,a,b,a,B,A,B,A,B,a,b,a,b,A,B,A,B,B,a,B,B,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,b,b,A,b,b,a,b,a,B,A,B,A,b,A,B,B,a,b,a,b,A,B,A,B,B,a,B,B,a,b,A,b,b,A,B,B,a],
  [A,b,b,a,B,B,a,B,A,b,b,A,b,b,a,b,a,B,A,B,A,b,b,a,b,a,B,a,b,a,b,A,B,A,B,B,a,B,B,a,b,A,b,b,A,B,B,a]]

theorem fourSize : fourRoots.length = 143 := by decide +kernel

theorem fourProduct (x y : G) :
    eval x y four = J1Half.product x y fourRoots := by
  have E : reduce fourRoots [] = four := by decide +kernel
  rw [← E, reduce_eq, eval_nil, mul_one]

theorem fourLaw (x y : G) (h : ∀ g : G, g ^ 5 = 1) : eval x y four = 1 := by
  rw [fourProduct]
  suffices ∀ rs : List Word, J1Half.product x y rs = 1 from this _
  intro rs
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change eval x y r ^ 5 * J1Half.product x y rs = 1
    rw [h, ih, one_mul]

#print axioms fourProduct
#print axioms fourLaw

end ShortPentagon
