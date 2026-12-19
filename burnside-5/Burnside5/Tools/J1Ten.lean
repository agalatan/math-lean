-- Burnside5/Tools/J1Ten.lean
import Mathlib.GroupTheory.FreeGroup.Basic

/-! A direct kernel-checkable fifth-power certificate in the free group.
No presentation of a finite quotient is involved. -/
namespace J1TenCertificate
inductive Letter where | a | b | A | B deriving DecidableEq
open Letter
abbrev Word := List Letter
def inverse : Letter → Letter
 | a => A | A => a | b => B | B => b

def push (l : Letter) : Word → Word
 | [] => [l]
 | t :: s => if l = inverse t then s else l :: t :: s

def run (r s : Word) : Word := r.foldr push s
def five (r s : Word) := run r (run r (run r (run r (run r s))))
def reduce (roots : List Word) (s : Word) : Word := roots.foldr five s

variable {G : Type*} [Group G] (x y : G)

def val : Letter → G
 | a => x | b => y | A => x⁻¹ | B => y⁻¹

def eval (w : Word) := (w.map (val x y)).prod
def product (rs : List Word) := (rs.map fun r => eval x y r ^ 5).prod

theorem eval_nil : eval x y [] = 1 := rfl
theorem eval_cons (l : Letter) (w : Word) :
    eval x y (l :: w) = val x y l * eval x y w := by simp [eval]

theorem eval_push (l : Letter) (w : Word) :
    eval x y (push l w) = val x y l * eval x y w := by
  cases w with
  | nil => exact eval_cons _ _ _ _
  | cons t w =>
    rw [push]
    split
    · rename_i h
      rw [h,eval_cons,show val x y (inverse t) = (val x y t)⁻¹ by cases t <;> simp [val,inverse],
          inv_mul_cancel_left]
    · exact eval_cons _ _ _ _

theorem eval_run (r s : Word) : eval x y (run r s) = eval x y r * eval x y s := by
  induction r with
  | nil => simp [run,eval_nil]
  | cons l r ih =>
    change eval x y (push l (run r s)) = _
    rw [eval_push,ih,eval_cons,mul_assoc]

theorem eval_five (r s : Word) : eval x y (five r s) = eval x y r ^ 5 * eval x y s := by
  simp only [five,eval_run,pow_succ,pow_zero,one_mul,mul_assoc]

theorem eval_reduce (rs : List Word) (s : Word) :
    eval x y (reduce rs s) = product x y rs * eval x y s := by
  induction rs with
  | nil => simp [reduce,product]
  | cons r rs ih =>
    change eval x y (five r (reduce rs s)) = _
    rw [eval_five,ih]
    simp only [product,List.map_cons,List.prod_cons,mul_assoc]

theorem join (rs ts : List Word) (s : Word) :
    reduce (rs ++ ts) s = reduce rs (reduce ts s) := List.foldr_append

theorem cert {rs : List Word} {w : Word} (ok : reduce rs [] = w) :
    product x y rs = eval x y w := by
  rw [← ok,eval_reduce,eval_nil,mul_one]

theorem trivial (h : ∀ g : G, g ^ 5 = 1) (rs : List Word) : product x y rs = 1 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [product,List.map_cons,List.prod_cons,h,one_mul] at *; exact ih

end J1TenCertificate

namespace J1TenCertificate
open Letter
set_option maxHeartbeats 0
set_option maxRecDepth 32768

/-- aabAABaBBabAbbABababABABaBabAbABabbabABBAB -/
def target : Word := [a,a,b,A,A,B,a,B,B,a,b,A,b,b,A,B,a,b,a,b,A,B,A,B,a,B,a,b,A,b,A,B,a,b,b,a,b,A,B,B,A,B]

def encode : Letter → Char
  | a => 'a' | b => 'b' | A => 'A' | B => 'B'

theorem spelling : target.map encode = "aabAABaBBabAbbABababABABaBabAbABabbabABBAB".toList := by decide +kernel

/-- The roots in multiplication order. -/
def roots : List Word := [
  [a,a,b,A,A,B,a,B,B,a,b,A,b,b,A,B,a,b,b,a,B,B,a,B,A,b,b,A,b,a,a,B,A,A],
  [a,a,b,A,A,B,a,B,B,a,b,A,b,b,A,B,a,B,B,a,B,A,b,b,A,b,a,a,B,A,A],
  [a,a,b,A,A,B,a,B,B,a,b,A,b,A,b,b,A,b,a,a,B,A,A],
  [a,a,b,A,A,B,a,B,B,a,a,a,B,A,A],
  [a,a,b,A,B,A,A],
  [a,a,b,a,a,b,b,A,B,A,A,B,A,A],
  [a,a,b,a,a,b,a,B,a,B,a,b,A,A,b,A,b,A,B,A,A,B,A,A],
  [a,a,b,a,a,b,a,B,a,B,a,a,B,a,B,a,b,A,A,b,A,A,b,A,b,A,B,A,A,B,A,A],
  [a,a,b,a,a,b,a,B,a,B,a,b,A,B,A,A,B,A,A],
  [a,a,b,a,a,b,a,B,A,b,A,A,b,A,B,a,a,B,a,b,A,B,A,A,B,A,A],
  [a,a,b,a,a,b,a,B,A,b,A,A,b,a,a,b,a,B,A,b,a,B,a,b,A,B,A,A,B,a,a,B,a,b,A,B,A,A,B,A,A],
  [a],
  [A,A,A,b,a,a,b,a,B,A,b,a],
  [A,B,a,b,A,B,A,A,B,a,a,B,a,b,A,B,A,b,a,B,A,b,A,A,b,a,a,b,a,B,A,b,a],
  [A,B,a,b,A,B,A,A,B,a,b,a,a,b,a,B,A,b,a],
  [A,B,a,b,A,B,A,B,A,b,a],
  [A,B,a,b,a,b,a,a,b,a,a,b,A,B,A,B,A,A,B,A,B,A,b,a],
  [A,B,a,b,a,b,a,a,b,A,B,A,B,A,b,a],
  [A,B,a,b,b,a],
  [A,B,B,A,B],
  [b,a,b,b,a,b,a,b,A,B,B,A,B],
  [b,a,b,b,a,B,A,B,B,A,B,a,b,b,a,b,A,B,B,A,B],
  [b,a,b,b,a,B,A,B,B,A,b,b,A,b,a,B,a,B,a,B,B,a,b,b,a,b,A,B,B,A,B],
  [b,a,b,b,a,B,A,B,B,A,b,b,A,B,a,b,b,a,b,A,B,B,A,B],
  [b,a,b,b,a,B,A,B,B,A,b,a,B,a,B,A,b,A,b,A,B,A,B,a,B,a,b,A,b,A,B,a,b,b,a,b,A,B,B,A,B]]

theorem size : roots.length = 25 ∧ (roots.map List.length).sum = 524 ∧ target.length = 42 := by decide +kernel

theorem checked : reduce roots [] = target := by decide +kernel

theorem power_identity {G : Type*} [Group G] (x y : G) :
    (roots.map (fun w => eval x y w ^ 5)).prod = eval x y target :=
  cert x y checked

abbrev X : FreeGroup Bool := FreeGroup.of false
abbrev Y : FreeGroup Bool := FreeGroup.of true

theorem in_free_group :
    (roots.map (fun w => eval X Y w ^ 5)).prod = eval X Y target :=
  power_identity X Y

theorem exponent_five {G : Type*} [Group G] (h : ∀ g : G, g ^ 5 = 1) (x y : G) :
    eval x y target = 1 :=
  (power_identity x y).symm.trans (trivial x y h roots)

#print axioms spelling
#print axioms size
#print axioms checked
#print axioms in_free_group
#print axioms exponent_five
end J1TenCertificate
