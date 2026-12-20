import J2Product
import Mathlib.Data.ZMod.Basic

/-! Magnus expansion of the two representatives through degree six.
False and true denote X and Y. Uppercase group letters are inverses. -/
namespace LiteralMagnus
open J1Half J1Half.Letter
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev Mon := List Bool
abbrev F := ZMod 5
def variableOf : Letter → Bool
  | a | A => false
  | b | B => true
def negative : Letter → Bool
  | a | b => false
  | A | B => true

/-- Left multiplication by a generator or its inverse. For example, if
g=(1+X)⁻¹ f, then g(Xu) = f(Xu) - g(u) and g(Yu) = f(Yu). -/
def prepend (t : Letter) (f : Mon → F) : Mon → F
  | [] => f []
  | v :: w =>
    if variableOf t != v then f (v :: w)
    else if negative t then f (v :: w) - prepend t f w
    else f (v :: w) + f w

def magnus (s : Word) : Mon → F := s.foldr prepend (fun w ↦ if w.isEmpty then 1 else 0)

def conjugator (i : ℕ) : Word := rev (List.replicate i b) ++ [a] ++ List.replicate (3*i) b
def factor (i : ℕ) : Word := conjugator i ++ [a,b,A,B] ++ rev (conjugator i)
def gridProduct : Word := factor 0 ++ factor 1 ++ factor 2 ++ factor 3 ++ factor 4

open Burnside5.Burnside
theorem gridProduct_is_J2 {G : Type*} [Group G] (x y : G) (h : y^5 = 1) :
    eval x y gridProduct = eval x y ImageComm.J2 := by
  have powb (i : ℕ) : eval x y (List.replicate i b) = y^i := by
    induction i with
    | zero => rw [List.replicate_zero, eval_nil, pow_zero]
    | succ i ih => rw [List.replicate_succ, eval_cons, ih, pow_succ']; rfl
  have eq (i : ℕ) : eval x y (factor i) = J2Orbit.term x y i := by
    simp only [factor, eval_append, eval_rev, conjugator, powb, eval_cons, eval_nil, val,
      mul_one, J2Orbit.term, mul_assoc, pow_mul]
  simp only [gridProduct, eval_append, eq, J2Orbit.product x y h]

def result (d : F) (w : Mon) : F :=
  if w.isEmpty then 1
  else if w == [false,true,true,true,true,true] then d
  else if w == [true,true,true,true,true,false] then -d
  else 0

def check (f g : Mon → F) : ℕ → Mon → Bool
  | 0, w => f w == g w
  | n+1, w => (f w == g w) && check f g n (false::w) && check f g n (true::w)

private theorem sound (f g : Mon → F) (n : ℕ) (u v : Mon) (h : check f g n v = true)
    (e : u.length ≤ n) : f (u.reverse ++ v) = g (u.reverse ++ v) := by
  induction n generalizing u v with
  | zero =>
    have t : u = [] := by simpa using e
    simpa [t] using (beq_iff_eq.mp (show (f v == g v) = true from h))
  | succ n ih =>
    rw [check, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    cases u with
    | nil => simpa using h.1.1
    | cons l u =>
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      have hlen : u.length ≤ n := by simpa using e
      cases l
      · exact ih u _ h.1.2 hlen
      · exact ih u _ h.2 hlen

private theorem eq_of_check (f g : Mon → F) (h : check f g 6 [] = true)
    (w : Mon) (len : w.length ≤ 6) : f w = g w := by
  simpa using sound f g 6 w.reverse [] h (by simpa using len)

theorem product_six (w : Mon) (len : w.length ≤ 6) :
    magnus gridProduct w = result 1 w :=
  eq_of_check _ _ (by decide +kernel) w len

theorem literal_six (w : Mon) (len : w.length ≤ 6) :
    magnus ImageComm.J2 w = result 2 w :=
  eq_of_check _ _ (by decide +kernel) w len

#print axioms gridProduct_is_J2
#print axioms product_six
#print axioms literal_six
end LiteralMagnus
