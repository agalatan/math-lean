-- J1Fractional.lean
import Mathlib.GroupTheory.FreeGroup.Basic

/-! A direct kernel-checkable fifth-power certificate in the free group.
No presentation of a finite quotient is involved. -/
namespace J1Fractional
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
def w1 : Word := [b,a,b,a,b,a,b,a,B,A,B,a,a,b,A,A,B,a,B,B,a,b,A,b,b,A,B,a,b,a,b,A,B,A,B,a,B,a,b,A,b,A,B,a,b,b,a,b]
def w2 : Word := [B,B,A,B,B,A,B,a,b,a,b,a,B,A,B,a,a,b,A,A,B,a,B,B,a,b,A,b,b,A,B,a,b,a,b,A,B,A,B,a,B,a,b,A,b,A,B]
def w3 : Word := [B,A,B,A,B,B,A,B,a,a,b,A,A,B,a,B,B,a,b,A,b,b,A,B,a,b,a,b,A,B,A,B,a,B,a,b,A,b,A,B,B,B,A,B,B,A,B]
def w4 : Word := [a,b,b,a,b,a,b,b,a,b,a,b,b,a,a,a,b,A,A,B,a,B,B,a,b,A,b,b,A,B,a,b,a,b,A,B,A,B,a,B,a,b,A,b,A,B,B,B,A,B]
def w5 : Word := [A,B,A,B,A,b,a,b,a,b,b,a,a,a,b,A,A,B,a,B,B,a,b,A,b,b,A,B,a,b,a,b,A,B,A,B,a,B,a,b,A,b,A,B,B,B,A,B,a,b]
def w6 : Word := [b,b,A,B,a,b,A,B,A,B,A,b,a,b,a,b,b,a,a,a,b,A,A,B,a,B,B,a,b,A,b,b,A,B,a,b,a,b,A,B,A,B,a,B,a,b,A,b,A]
def w7 : Word := [a,B,a,B,a,b,A,B,a,b,A,B,A,B,A,b,a,b,a,b,b,a,a,a,b,A,A,B,a,B,B,a,b,A,b,b,A,B,a,b,a,b,A,B,A,B,a,B,a]
def w8 : Word := [A,A,b,A,A,B,a,B,B,a,b,A,b,b,A,B,a,b,a,b,A,B,A,B,a,B,a,a,B,a,B,a,b,A,B,a,b,A,B,A,B,A,b,a,b,a,b,b]
def w9 : Word := [A,B,A,B,A,b,A,A,b,A,A,B,a,B,B,a,b,A,b,b,A,B,a,b,a,b,A,B,A,B,a,B,a,a,B,a,B,a,b,A,B,a,b,A,B,A,B,A]
def w10 : Word := [a,B,A,b,a,B,A,b,a,B,A,A,B,A,A,B,A,B,A,b,A,A,b,A,A,B,a,B,B,a,b,A,b,b,A,B,a,b,a,b,A,B,A,B,a,B,a,a,B,a]
def w11 : Word := [a,a,b,a,a,b,a,B,A,b,A,A,b,A,A,B,a,B,B,a,b,A,b,b,A,B,a,b,a,b,A,B,A,B,a,B,a,a,B,a,a,B,A,b,a,B,A,b,a]
def w12 : Word := [A,b,A,A,b,A,A,A,b,a,B,A,b,a,a,a,b,a,a,b,a,B,A,b,A,A,b,A,A,B,a,B,B,a,b,A,b,b,A,B,a,b,a,b,A,B,A,B]
def w13 : Word := [A,A,b,a,a,b,a,B,A,b,A,A,b,A,A,B,a,B,B,a,b,A,b,b,A,B,a,b,a,b,A,B,A,B,A,b,A,A,b,A,A,A,b,a,B,A,b]
def w14 : Word := [a,a,b,a,B,A,b,A,A,b,a,a,b,a,B,A,b,A,A,b,A,A,B,a,B,B,a,b,A,b,b,A,B,a,b,a,b,A,B,A,B,A,b,A,A,b]
def w15 : Word := [A,B,A,A,B,a,a,B,a,b,A,B,A,A,B,a,a,B,a,b,A,B,A,A,A,A,B,a,B,B,a,b,A,b,b,A,B,a,b,a,b,A,B,A]
def w16 : Word := [a,b,a,a,b,a,a,a,a,B,a,b,A,B,A,A,B,a,a,B,a,b,A,B,A,A,A,A,B,a,B,B,a,b,A,b,b,A,B,a,b,a,b]
def w17 : Word := [B,A,B,a,b,a,a,a,a,B,a,b,A,B,A,A,B,a,a,B,a,b,A,B,A,A,A,A,B,a,B,B,a,b,A,b,b,A,B]
def w18 : Word := [A,B,a,b,A,B,A,A,B,a,a,B,a,b,A,B,A,A,A,A,B,a,B,B,a,b,A,b,b,A,B,B,A,B,a,b]
def w19 : Word := [B,A,b,a,B,A,b,a,B,A,A,A,B,a,a,B,a,b,A,B,A,A,A,A,B,a,B,B,a,b,A,b,b,A,B,B]
def w20 : Word := [b,b,A,b,a,B,A,b,a,B,A,A,A,B,a,a,B,a,b,A,B,A,A,A,A,B,a,B,B,a,b,A,b,b,A]
def w21 : Word := [B,a,B,B,a,B,a,B,A,b,a,B,A,A,A,B,a,a,B,a,b,A,B,A,A,A,A,B,a,B,B,a]
def w22 : Word := [A,b,b,A,b,A,b,b,A,b,A,b,A,b,a,B,A,A,A,B,a,a,B,a,b,A,B,A,A,A,A]
def w23 : Word := [a,B,a,B,a,b,A,b,A,b,A,b,a,B,A,A,A,B,a,a,B,a,b,A,B,A,A,A,A,A,b]
def w24 : Word := [a,a,B,a,a,B,a,b,A,B,A,A,A,A,A,b,a,B,a,B,a,b,A,b,A,b,A,b,a,B]
def w25 : Word := [a,B,a,a,B,a,a,B,a,a,B,a,b,A,B,A,A,A,A,A,b,a,B,a,B,a]
def w26 : Word := [a,B,a,a,B,a,a,B,a,a,B,a,a,B,a]
def w27 : Word := []

/-- Lengths after free and cyclic reduction, starting at J1. -/
theorem lengths : [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27].map List.length =
    [42, 48, 47, 47, 50, 50, 49, 49, 48, 48, 50, 49, 48, 47, 46, 44, 43, 39, 36, 36, 35, 32, 31, 31, 30, 26, 15, 0] := by decide +kernel

/-- After rotating, q appears twice, followed by at least the first letter
of the next copy. Thus replacing q² by (q⁻¹)³ cancels at least one pair.
The second equality checks the freely reduced word after the substitution,
including a possible final cyclic conjugation by h. -/
inductive Cascade : Word → Prop where
  | empty : Cascade []
  | next (s t q h : Word) (i : ℕ)
      (lengths : 0 < q.length ∧ q.length ≤ 10 ∧ i < s.length)
      (matchQ : (s.drop i ++ s.take i).take (2 * q.length + 1) = q ++ q ++ q.take 1)
      (reduction : five (rev q) (run (s.drop i ++ s.take i) []) = h ++ t ++ rev h)
      (rest : Cascade t) : Cascade s

theorem sound (exp5 : ∀ g : G, g ^ 5 = 1) {s : Word} (C : Cascade s) :
    eval x y s = 1 := by
  induction C with
  | empty => exact eval_nil x y
  | next s t q h i _ _ reduction _ ih =>
    exact one_step x y exp5 s t i (rev q) h reduction ih

/-- The 26 steps after the initial left multiplication. -/
theorem path : Cascade w1 := by
  refine Cascade.next w1 w2 [a,b,b] [] 43 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w2 w3 [a,b] [] 7 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w3 w4 [B,A,B,B,A] [] 44 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w4 w5 [b,a] [] 2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w5 w6 [B] [] 43 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w6 w7 [b,A] [] 45 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w7 w8 [a] [] 21 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w8 w9 [b,a] [] 42 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w9 w10 [B,a,b,A] [] 36 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w10 w11 [B,A,A] [] 9 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w11 w12 [a,B,a] [] 34 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w12 w13 [a] [] 13 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w13 w14 [A] [] 39 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w14 w15 [B,A,b,A,A,b,a,a,b,a] [] 40 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w15 w16 [A,B,A] [] 41 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w16 w17 [a,b] [] 39 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w17 w18 [a] [] 5 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w18 w19 [A,B,a,b] [] 32 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w19 w20 [B] [] 34 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w20 w21 [b,A,b] [] 30 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w21 w22 [B,a,B,B,a] [] 27 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w22 w23 [b,A] [] 2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w23 w24 [A] [] 14 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w24 w25 [b,A] [] 21 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w25 w26 [A] [b,a,B] 15 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine Cascade.next w26 w27 [a,B,a] [] 0 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  exact Cascade.empty

/-- The only unrestricted multiplication uses the eight-letter base babbaBAB. -/
theorem initial :
    five [b,a,b,b,a,B,A,B] (run target []) = [b,a,b,b,a] ++ w1 ++ rev [b,a,b,b,a] := by
  decide +kernel

theorem collapse (exp5 : ∀ g : G, g ^ 5 = 1) : eval x y target = 1 := by
  refine one_step x y exp5 target w1 0 [b,a,b,b,a,B,A,B] [b,a,b,b,a] ?_ (sound x y exp5 path)
  simpa only [List.drop_zero, List.take_zero, List.append_nil] using initial

#print axioms spelling
#print axioms lengths
#print axioms initial
#print axioms path
#print axioms collapse
end J1Fractional
