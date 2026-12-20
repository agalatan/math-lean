-- J₁ with half-overlaps and the five-commutator expressions
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic.Group

/-! A direct kernel-checkable fifth-power certificate in the free group.
No presentation of a finite quotient is involved. -/
namespace J1Half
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

def rev (w : Word) : Word := w.reverse.map inverse
theorem eval_append (u v : Word) : eval x y (u ++ v) = eval x y u * eval x y v := by
  simp [eval]
theorem eval_rev (u : Word) : eval x y (rev u) = (eval x y u)⁻¹ := by
  induction u with
  | nil => simp [rev,eval_nil]
  | cons c u ih =>
    have e : rev (c :: u) = rev u ++ [inverse c] := by simp [rev]
    rw [e,eval_append,ih,eval_cons,eval_cons,eval_nil,mul_one,mul_inv_rev]
    cases c <;> simp [val,inverse]

/-- Rotate to the left by i, multiply by the fifth power of r on the left,
    and freely reduce. The result is a conjugate of the next word. -/
theorem one_step (exp5 : ∀ g : G, g ^ 5 = 1) (s t : Word) (i : ℕ) (r h : Word)
    (ok : five r (run (s.drop i ++ s.take i) []) = h ++ t ++ rev h)
    (done : eval x y t = 1) : eval x y s = 1 := by
  have E := congrArg (eval x y) ok
  rw [eval_five,eval_run,eval_nil,exp5,one_mul,mul_one,eval_append,eval_append,
    eval_append,eval_rev,done,mul_one,mul_inv_cancel] at E
  have H := inv_eq_of_mul_eq_one_right E
  calc
    _ = eval x y (s.take i ++ s.drop i) := by rw [List.take_append_drop]
    _ = 1 := by rw [eval_append,← H,inv_mul_cancel]

set_option maxHeartbeats 0
set_option maxRecDepth 32768
/-- aabAABaBBabAbbABababABABaBabAbABabbabABBAB -/
def target : Word := [a,a,b,A,A,B,a,B,B,a,b,A,b,b,A,B,a,b,a,b,A,B,A,B,a,B,a,b,A,b,A,B,a,b,b,a,b,A,B,B,A,B]

def encode : Letter → Char
  | a => 'a' | b => 'b' | A => 'A' | B => 'B'

theorem spelling : target.map encode = "aabAABaBBabAbbABababABABaBabAbABabbabABBAB".toList := by decide +kernel

abbrev w0 := target
def w1 : Word := [a,b,a,a,b,a,B,A,b,a,a,b,a,a,b,a,B,A,b,a,a,b,a,a,b,a,B,A,b,a,a,b,a,a,b,a,B,A,b,a,a,b,a,a,b,a,B,A,b,a,a,a,b,A,A,B,a,B,B,a,b,A,b,b,A,B,a,b,a,b,A,B,A,B,a,B,a,b,A,b,A,B,a,b,b,a,b,A,B,B,A,B]
def w2 : Word := [A,A,b,A,A,B,a,B,B,a,b,A,b,b,A,B,a,b,a,b,A,B,A,B,a,B,a,b,A,b,A,B,a,b,b,a,b,A,B,B,A,B,a,b,a,a,b,a,B,A,b,a,a,b,a,a,b,a,B,A,b,a,a,b,a,a,b,a,B,A,b,a,a,b,a,a,b,a,B,A,b,a,a,b,a,a,b,a,B,A,b]
def w3 : Word := [A,A,B,A,A,B,A,B,A,b,A,A,b,A,A,B,a,B,B,a,b,A,b,b,A,B,a,b,a,b,A,B,A,B,a,B,a,b,A,b,A,B,a,b,b,a,b,A,B,B,A,B,a,b,a,a,b,a,B,A,b,a,a,b,a,a,b,a,B,A,b,a,a,b,a,a,b,a,B,A,b,a,a,b,a,a,b,a,B,A]
def w4 : Word := [A,B,a,b,A,B,A,A,B,A,A,B,A,A,B,A,A,B,A,B,A,b,A,A,b,A,A,B,a,B,B,a,b,A,b,b,A,B,a,b,a,b,A,B,A,B,a,B,a,b,A,b,A,B,a,b,b,a,b,A,B,B,A,B]
def w5 : Word := [a,b,a,b,a,a,b,A,B,A,A,B,A,A,B,A,A,B,A,A,B,A,B,A,b,A,A,b,A,A,B,a,B,B,a,b,A,b,b,A,B,a,b,a,b,A,B,A,B,a,B,a,b,A,b,A,B,a,b,b,a,b,A,B]
def w6 : Word := [a,b,a,a,b,a,a,b,a,a,b,a,a,b,a,B,A,b,A,A,b,A,A,B,a,B,B,a,b,A,b,b,A,B,a,b,a,b,A,B,A,B,a,B,a,b,A,b,A,B,a,b,b,a,b,A,B,a,b,a,b,a,a,b]
def w7 : Word := [A,B,A,B,A,A,B,A,B,A,A,B,a,b,a,a,b,a,a,b,a,B,A,b,A,A,b,A,A,B,a,B,B,a,b,A,b,b,A,B,a,b,a,b,A,B,A,B,a,B,a,b,A,b,A,B,a,b,b,a,b,A,B]
def w8 : Word := [b,a,b,a,b,A,B,a,b,a,a,b,a,a,b,a,B,A,b,A,A,b,A,A,B,a,B,B,a,b,A,b,b,A,B,a,b,a,b,A,B,A,B,a,B,a,b,A,b,A,B,a,b,b,a,b,A,B,A,B,A,B,A]
def w9 : Word := [b,a,b,b,a,b,a,b,A,B,a,b,a,a,b,a,a,b,a,B,A,b,A,A,b,A,A,B,a,B,B,a,b,A,b,b,A,B,a,b,a,b,A,B,A,B,a,B,a,b,A,b,A,B,a,b,b,a,b]
def w10 : Word := [B,B,A,B,a,b,A,B,a,b,a,a,b,a,a,b,a,B,A,b,A,A,b,A,A,B,a,B,B,a,b,A,b,b,A,B,a,b,a,b,A,B,A,B,a,B,a,b,A,b,A,B]
def w11 : Word := [b,b,A,B,a,b,A,B,a,b,a,a,b,a,a,b,a,B,A,b,A,A,b,A,A,B,a,B,B,a,b,A,b,b,A,B,a,b,a,b,A,B,A,B,a,B,a,b,A,b,A]
def w12 : Word := [a,B,a,B,a,b,A,B,a,b,A,B,a,b,a,a,b,a,a,b,a,B,A,b,A,A,b,A,A,B,a,B,B,a,b,A,b,b,A,B,a,b,a,b,A,B,A,B,a,B,a]
def w13 : Word := [a,B,A,b,a,B,A,b,a,a,a,b,a,a,b,a,B,A,b,A,A,b,A,A,B,a,B,B,a,b,A,b,b,A,B,a,b,a,b,A,B,A,B,a,B,a,a,B,a]
def w14 : Word := [A,A,b,a,a,b,a,B,A,b,A,A,b,A,A,B,a,B,B,a,b,A,b,b,A,B,a,b,a,b,A,B,A,B,a,B,a,a,B,a,a,B,A,b,a,B,A,b]
def w15 : Word := [A,b,A,A,b,A,A,A,b,a,B,A,b,A,A,b,a,a,b,a,B,A,b,A,A,b,A,A,B,a,B,B,a,b,A,b,b,A,B,a,b,a,b,A,B,A,B]
def w16 : Word := [a,a,b,a,B,A,b,A,A,b,a,a,b,a,B,A,b,A,A,b,A,A,B,a,B,B,a,b,A,b,b,A,B,a,b,a,b,A,B,A,B,A,b,A,A,b]
def w17 : Word := [A,B,A,A,B,a,a,B,a,b,A,B,A,A,B,a,a,B,a,b,A,B,A,A,A,A,B,a,B,B,a,b,A,b,b,A,B,a,b,a,b,A,B,A]
def w18 : Word := [a,B,a,B,B,a,b,A,b,b,A,B,a,b,a,b,A,B,A,A,B,A,A,B,a,a,B,a,b,A,B,A,A,B,a,a,B,a,b,A,B]
def w19 : Word := [a,b,a,a,b,a,a,a,a,B,a,b,A,B,A,A,B,a,a,B,a,b,A,B,a,B,a,B,B,a,b,A,b,b,A,B,a,b,a,b]
def w20 : Word := [A,B,a,b,A,B,A,A,B,a,a,B,a,b,A,B,a,B,a,B,B,a,b,A,b,b,A,B,a,b,a,b,a,b,a,a,b]
def w21 : Word := [B,A,B,a,b,A,B,a,b,A,B,A,A,B,a,a,B,a,b,A,B,a,B,a,B,B,a,b,A,b,b,A,B]
def w22 : Word := [B,A,b,a,B,A,b,a,B,A,A,A,B,a,a,B,a,b,A,B,a,B,a,B,B,a,b,A,b,b,A,B,B]
def w23 : Word := [a,a,B,a,a,B,a,b,A,B,a,B,a,B,B,a,b,A,b,b,A,B,B,B,A,b,a,B,A,b,a,B]
def w24 : Word := [b,b,A,b,a,B,A,b,a,B,a,a,B,a,a,B,a,b,A,B,a,B,a,B,B,a,b,A,b,b,A]
def w25 : Word := [A,b,A,A,b,A,b,A,B,a,B,a,B,B,a,b,A,b,b,A,b,b,A,b,a,B,A,b]
def w26 : Word := [B,a,B,a,B,B,a,B,a,B,B,a,b,A,b,b,A,b,b,A,b,a,B,A,b,A,b,A]
def w27 : Word := [B,a,B,a,B,B,a,B,a,B,B,a,B,a,B,B,a,b,A,b,b,A,b,b,A,b,a,B]
def w28 : Word := [B,a,B,B,a,B,a,B,B,a,B,a,B,B,a,B,a,B,B,a,B,a,B,B,a]
def w29 : Word := []

/-- Lengths after free and cyclic reduction, starting at J1. -/
theorem lengths : [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29].map List.length =
    [42, 92, 91, 90, 64, 64, 64, 63, 63, 59, 52, 51, 51, 49, 48, 47, 46, 44, 41, 40, 37, 33, 33, 32, 31, 28, 28, 28, 25, 0] := by decide +kernel

/-- After rotating, at least half of the fifth power of q matches. Thus replacing q² by (q⁻¹)³ cancels at least one pair.
The second equality checks the freely reduced word after the substitution,
including a possible final cyclic conjugation by h. -/
inductive Cascade : Word → Prop where
  | empty : Cascade []
  | next (s t q h : Word) (i : ℕ)
      (lengths : 0 < q.length ∧ q.length ≤ 10 ∧ i < s.length)
      (matchQ : (s.drop i ++ s.take i).take ((5 * q.length + 1) / 2) =
        (q ++ q ++ q ++ q ++ q).take ((5 * q.length + 1) / 2))
      (reduction : five (rev q) (run (s.drop i ++ s.take i) []) = h ++ t ++ rev h)
      (rest : Cascade t) : Cascade s

theorem sound (exp5 : ∀ g : G, g ^ 5 = 1) {s : Word} (C : Cascade s) :
    eval x y s = 1 := by
  induction C with
  | empty => exact eval_nil x y
  | next s t q h i _ _ reduction _ ih =>
    exact one_step x y exp5 s t i (rev q) h reduction ih

/-- The 28 steps after the initial left multiplication. -/
theorem path : Cascade w1 := by
  refine Cascade.next w1 w2 [a] [] 49 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w2 w3 [b,a,a] [] 80 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w3 w4 [a,b,a,a,b,a,B,A,b,a] [] 52 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w4 w5 [B,A] [] 61 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w5 w6 [A,B,A,A,B,A] [] 7 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w6 w7 [a,b,a,b,a] [] 57 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w7 w8 [A,B] [] 5 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w8 w9 [A,B] [] 56 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w9 w10 [a,b,b] [] 54 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w10 w11 [B] [] 51 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w11 w12 [b,A] [] 47 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w12 w13 [B,a,b,A] [] 3 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w13 w14 [a] [] 8 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w14 w15 [a,B,a] [] 34 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w15 w16 [A] [] 5 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w16 w17 [B,A,b,A,A,b,a,a,b,a] [] 40 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w17 w18 [A] [] 22 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w18 w19 [A,B,A] [] 16 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w19 w20 [a] [] 5 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w20 w21 [a,b] [] 28 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w21 w22 [A,B,a,b] [] 1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w22 w23 [A] [] 9 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w23 w24 [B] [] 21 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w24 w25 [a,B,a] [] 8 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w25 w26 [A,b] [] 3 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w26 w27 [A,b] [] 23 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w27 w28 [b,A,b] [] 17 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w28 w29 [B,a,B,B,a] [] 0 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  exact Cascade.empty

/-- The only unrestricted multiplication uses the ten-letter base abaabaBAba. -/
theorem initial :
    five [a,b,a,a,b,a,B,A,b,a] (run target []) = [] ++ w1 ++ rev [] := by
  decide +kernel

theorem collapse (exp5 : ∀ g : G, g ^ 5 = 1) : eval x y target = 1 := by
  refine one_step x y exp5 target w1 0 [a,b,a,a,b,a,B,A,b,a] [] ?_ (sound x y exp5 path)
  simpa only [List.drop_zero, List.take_zero, List.append_nil] using initial

#print axioms spelling
#print axioms lengths
#print axioms initial
#print axioms path
#print axioms collapse
end J1Half


/-! The five-commutator product, and its relation to J₂.
Use [u,v] = u v u⁻¹ v⁻¹. The result called twist is an equivalence only. -/
namespace ImageComm
open J1Half J1Half.Letter
variable {G : Type*} [Group G] (x y : G)

def c (t : G) := (x*t*x)*y*(x*t*x)⁻¹*y⁻¹
def Y := x*y*x⁻¹
def row (t : G) :=
  (c x y 1 * t) * (c x y (y⁻¹*y⁻¹) * t) * (c x y y * t) *
  (c x y y⁻¹ * t) * (c x y (y*y) * t)

def J2 : Word := [a,a,b,A,B,A,B,a,B,B,a,b,A,b,A,B,a,b,a,b,A,B,B,A,B,a,B,a,b,A,A,B,a,b,b,a,b,A,b,b,A,B]
theorem spelling : J2.map encode = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB".toList := by decide +kernel

theorem image_eq : row x y 1 = eval x y target := by
  simp only [row,c,target,eval_cons,eval_nil,val, mul_inv_rev, inv_inv,
    mul_one, mul_assoc]

theorem image_identity (h : ∀ g : G, g ^ 5 = 1) :
    (x^2*y*(x^2)⁻¹*y⁻¹) * c x y (y⁻¹*y⁻¹) * c x y y * c x y y⁻¹ * c x y (y*y) = 1 := by
  have e := (image_eq x y).trans (collapse x y h)
  simpa only [row, c, mul_one, pow_two] using e

-- Treat the opposite commutator convention by inverting both generators.
def opp (t : G) := (x*t*x)⁻¹*y⁻¹*(x*t*x)*y
theorem opposite_identity (h : ∀ g : G, g ^ 5 = 1) :
    ((x^2)⁻¹*y⁻¹*(x^2)*y) * opp x y (y⁻¹*y⁻¹) * opp x y y *
      opp x y y⁻¹ * opp x y (y*y) = 1 := by
  simpa only [c, opp, mul_inv_rev, pow_two, inv_inv, mul_assoc] using
    image_identity x⁻¹ y⁻¹ h

private theorem factor0 :
    (Y x y)⁻¹ * c x y y = eval x y [a,a,b,A,B,A,B] := by
  simp only [Y,c,eval_cons,eval_nil,val,mul_one]
  group

private theorem factor1 :
    (Y x y)⁻¹ * c x y y⁻¹ = eval x y [a,B,B,a,b,A,b,A,B] := by
  simp only [Y,c,eval_cons,eval_nil,val,mul_one]
  group

private theorem factor2 :
    (Y x y)⁻¹ * c x y (y*y) = eval x y [a,b,a,b,A,B,B,A,B] := by
  simp only [Y,c,eval_cons,eval_nil,val,mul_one]
  group

private theorem factor3 :
    (Y x y)⁻¹ * c x y 1 = eval x y [a,B,a,b,A,A,B] := by
  simp only [Y,c,eval_cons,eval_nil,val,mul_one]
  group

private theorem factor4 (h : y^5 = 1) :
    (Y x y)⁻¹ * c x y (y⁻¹*y⁻¹) = eval x y [a,b,b,a,b,A,b,b,A,B] := by
  simp only [Y,c,eval_cons,eval_nil,val,mul_one]
  calc
    _ = x * (y⁻¹*y⁻¹*y⁻¹) * (x*y*x⁻¹*y*y*x⁻¹*y⁻¹) := by
      simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
    _ = _ := by
      have e : y⁻¹*y⁻¹*y⁻¹ = y*y := by
        rw [← mul_inv_rev, ← mul_inv_rev, inv_eq_iff_mul_eq_one]
        simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using h
      rw [e]
      simp only [mul_assoc]


theorem twist (h : y^5 = 1) :
    eval x y J2 = 1 ↔ row x y (Y x y)⁻¹ = 1 := by
  let t := (Y x y)⁻¹
  let p := c x y 1 * t * (c x y (y⁻¹*y⁻¹))
  let q := (t * c x y y) * (t * c x y y⁻¹) * (t * c x y (y*y)) * t
  have r : row x y t = p*q := by simp only [row,p,q,mul_assoc]
  have s : q*p = eval x y J2 := by
    have e : q*p = (t*c x y y)*(t*c x y y⁻¹)*(t*c x y (y*y))*
        (t*c x y 1)*(t*c x y (y⁻¹*y⁻¹)) := by simp only [q,p,mul_assoc]
    rw [e]
    unfold t
    rw [factor0, factor1, factor2, factor3, factor4 x y h]
    simp only [J2,eval_cons,eval_nil,mul_one,mul_assoc]
  rw [← s, r, mul_eq_one_comm]

#print axioms image_identity
#print axioms opposite_identity
#print axioms twist
end ImageComm
