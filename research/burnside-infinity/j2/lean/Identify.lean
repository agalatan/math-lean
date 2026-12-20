import Cells
import ShortPentagon

/-! Identification of the three off-axis products. The word reductions here
only use exponent five on individual generators. -/
namespace Burnside5.Burnside.J2Grid
open J1Half J1Half.Letter
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

def triplePush (l : Letter) : Word → Word
  | [] => [l]
  | [t] => if l = inverse t then [] else [l,t]
  | t :: u :: s => if l = inverse t then u :: s else
    if l = t ∧ t = u then inverse t :: inverse t :: s else l :: t :: u :: s

def norm (s : Word) : Word := s.foldr triplePush []
variable {G : Type*} [Group G] (x y : G)

private theorem neg (l : Letter) : val x y (inverse l) = (val x y l)⁻¹ := by
  cases l <;> simp [val,inverse]

private theorem triple (h : Five G) (z : G) : z⁻¹ * z⁻¹ = z * z * z := by
  rw [← mul_inv_rev, inv_eq_iff_mul_eq_one]
  simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using h z

private theorem pushed (h : Five G) (l : Letter) (w : Word) :
    eval x y (triplePush l w) = val x y l * eval x y w := by
  match w with
  | [] => rfl
  | [t] =>
    rw [triplePush]
    split
    · rename_i e
      rw [e, neg, eval_cons, inv_mul_cancel_left]
    · exact eval_cons x y _ _
  | t :: u :: s =>
    rw [triplePush]
    split
    · rename_i e
      rw [e, neg, eval_cons x y t, inv_mul_cancel_left]
    · split
      · rename_i e
        obtain ⟨rfl,rfl⟩ := e
        simp only [eval_cons, neg, ← mul_assoc, triple h]
      · exact eval_cons x y _ _

private theorem normal (h : Five G) (s : Word) : eval x y (norm s) = eval x y s := by
  induction s with
  | nil => rfl
  | cons l s ih =>
    change eval x y (triplePush l (norm s)) = _
    rw [pushed x y h, ih, eval_cons]

def root (s : Idx) : Word := rev (List.replicate (s.val/5) b) ++ [a] ++ List.replicate (s.val%5) b
def spelling (s : Idx) : Word := root s ++ [a,b,A,B] ++ rev (root s)
def path (p : Idx) : Word :=
  spelling 0 ++ spelling p ++ spelling (progression 2 p) ++
    spelling (progression 3 p) ++ spelling (progression 4 p)
def line (p : Idx) : G := cell x y 0 * cell x y p * cell x y (progression 2 p) *
  cell x y (progression 3 p) * cell x y (progression 4 p)

private theorem spelling_eq (s : Idx) : eval x y (spelling s) = cell x y s := by
  have powb (i : ℕ) : eval x y (List.replicate i b) = y^i := by
    induction i with
    | zero => rw [List.replicate_zero, eval_nil, pow_zero]
    | succ i ih => rw [List.replicate_succ, eval_cons, ih, pow_succ']; rfl
  simp only [spelling, eval_append, eval_rev, root, powb, eval_cons, eval_nil, val, mul_one, cell,
    mul_assoc]

theorem path_eq (h : Five G) (p : Idx) : line x y p = eval x y (norm (path p)) := by
  rw [normal x y h]
  simp only [path, eval_append, spelling_eq, line]

def companion : Word := [a,b,A,A,B,B,a,b,a,b,A,B,B,A,B,B,a,B,B,a,b,A,b,A,B,B,a,a,b,A,B,A,B,B,a,b,b,a,b,A,b,b,A,B,B,a,B]

def reflected : Letter → Word
  | a => [A] | A => [a] | b => [b,b] | B => [B,B]

private theorem reflect (s : Word) : eval x y (s.flatMap reflected) = eval x⁻¹ (y^2) s := by
  induction s with
  | nil => rfl
  | cons l s ih =>
    rw [List.flatMap_cons, eval_append, ih, eval_cons x⁻¹ (y^2)]
    cases l <;> simp [reflected,eval_cons,eval_nil,val,pow_two]

private theorem cyclic (h : Five G) (p : Idx) (s u : Word)
    (e : norm (path p) = norm (u ++ s ++ rev u)) :
    line x y p = 1 ↔ eval x y s = 1 := by
  rw [path_eq x y h, e, normal x y h, eval_append, eval_append, eval_rev,
    mul_inv_eq_one, mul_eq_left]

theorem first_iff (h : Five G) : line x y 8 = 1 ↔ eval x y ImageComm.J2 = 1 := by
  apply cyclic x y h _ _ []
  decide +kernel

theorem second_iff (h : Five G) : line x y 12 = 1 ↔ eval x y companion = 1 := by
  apply cyclic x y h _ _ [a,a,b,A,B,A,B,B,a,b,b,a,b,A,b,b,A,B,B,a,B]
  decide +kernel

theorem third (h : Five G) : line x y 16 = 1 := by
  apply (cyclic x y h _ (ShortPentagon.four.flatMap reflected) [B,B,a] (by decide +kernel)).mpr
  rw [reflect]
  exact ShortPentagon.fourLaw _ _ h

#print axioms first_iff
#print axioms second_iff
#print axioms third
end Burnside5.Burnside.J2Grid
