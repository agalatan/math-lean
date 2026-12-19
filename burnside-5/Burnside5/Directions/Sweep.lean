-- Burnside5/Directions/Sweep.lean
import Burnside5.Directions.Lanes
import Burnside5.Directions.Masks

namespace Burnside5

/-! A coefficient engine for binary words. Every bit position is one evaluation.
The tree stores a coefficient at a word w and two subtrees for xw and yw.
The row at w stores its Magnus coefficient on each suffix of a repeated word. -/
namespace Burnside.Sweep
open Burnside.Lanes

abbrev W := List Bool
abbrev Tape := List (Nat × Nat)
abbrev Row := List V
abbrev Weights := List (W × K)
abbrev Planes := List (K × K)

inductive Tree where
  | tip
  | node (k : K) (l r : Tree)

def entries : Tree → W → Weights
  | .tip, _ => []
  | .node k l r, w =>
    (w,k) :: (entries l (false::w) ++ entries r (true::w))

def valid : Tree → Nat → Bool
  | .tip, _ => true
  | .node _ l r, d => decide (d ≤ 12) && valid l (d+1) && valid r (d+1)

def head (r : Row) : V := r.headD zero

def step (a : Bool) : Tape → Row → Row
  | [], _ => [zero]
  | p :: ps, r =>
    let t := step a ps r.tail
    add (head t) (gate (if a then p.2 else p.1) (head r.tail)) :: t

def start (on : Nat) (ps : Tape) : Row := List.replicate (ps.length+1) (one on)

def card (a : Bool) (on : Nat) (ps : Tape) : V := head (step a ps (start on ps))

def powerTape (ps : Tape) : Tape := (List.replicate 5 ps).flatten

def combine (n : Nat) (r : Row) : V :=
  add (mul 2 (add (head (r.drop n)) (head r))) (head (r.drop (n+n)))

def score (ps : Tape) (n : Nat) : Tree → Row → V
  | .tip, _ => zero
  | .node k l t, r =>
    let left := score ps n l (step false ps r)
    let right := score ps n t (step true ps r)
    add (mul k (combine n r)) (add left right)

def zerosAt (on : Nat) (a : V) : Nat :=
  (on ^^^ (a.low ||| a.med ||| a.high)) |||
  (a.low &&& (on ^^^ a.med) &&& a.high)

def plane (on : Nat) (x y : V) (p : K × K) : Nat :=
  zerosAt on (add (mul p.1 x) (mul p.2 y))

def test (T : Tree) (P : Planes) (n : Nat) : Bool :=
  let on := Masks.ones n
  let ps := Masks.letters n
  let x := card false on ps
  let y := card true on ps
  let tape := powerTape ps
  let s := score (tape ++ tape) tape.length T (start on (tape ++ tape))
  P.all (fun p => allZero (plane on x y p) s)

def check (T : Tree) (P : Planes) : Bool :=
  valid T 0 && (List.range 17).all (test T P)

variable (C : W → W → K)

structure Law : Prop where
  unit : ∀ u, C [] u = 1
  empty : ∀ a w, C (a::w) [] = 0
  next : ∀ a w b u, (a::w).length ≤ 12 →
    C (a::w) (b::u) = C (a::w) u + (if a = b then C w u else 0)

def Good (i : Nat) (w : W) : Row → W → Prop
  | r, [] => get (head r) i = C w []
  | r, b::u => get (head r) i = C w (b::u) ∧ Good i w r.tail u

variable {C} {i : Nat} {ps : Tape} {w u : W} {r : Row}

theorem Good.first (h : Good C i w r u) : get (head r) i = C w u := by
  cases u with
  | nil => exact h
  | cons => exact h.1

theorem Good.drop {v : W} (h : Good C i w r (u ++ v)) :
    Good C i w (r.drop u.length) v := by
  induction u generalizing r with
  | nil => exact h
  | cons a u ih =>
    rw [List.cons_append,Good] at h
    cases r <;> simpa using ih h.2

theorem sizeEq (a : Masks.Match i ps u) : ps.length = u.length := by
  induction ps generalizing u with
  | nil => cases u with
    | nil => rfl
    | cons => exact False.elim a
  | cons b ps ih => cases u with
    | nil => exact False.elim a
    | cons => simp only [Masks.Match] at a; simp [ih a.2]

theorem init_good (law : Law C) {on : Nat} (o : on.testBit i = true)
    (a : Masks.Match i ps u) : Good C i [] (start on ps) u := by
  unfold start
  rw [sizeEq a]
  clear a
  induction u with
  | nil => exact (get_one on i o).trans (law.unit []).symm
  | cons b u ih =>
    rw [Good, List.length_cons,List.replicate_succ]
    exact ⟨(get_one on i o).trans (law.unit _).symm,ih⟩

theorem Good.step_ok (law : Law C) (h : Good C i w r u)
    (a : Bool) (hw : (a::w).length ≤ 12) (m : Masks.Match i ps u) :
    Good C i (a::w) (step a ps r) u := by
  induction ps generalizing u r with
  | nil => cases u with
    | nil => exact (get_zero i).trans (law.empty a w).symm
    | cons => exact False.elim m
  | cons p ps ih => cases u with
    | nil => exact False.elim m
    | cons b u =>
      rw [Masks.Match] at m
      rw [Good] at h
      have g := ih h.2 m.2
      rw [step,Good]
      refine ⟨?_,g⟩
      change get (add (head (step a ps r.tail))
        (gate (if a then p.2 else p.1) (head r.tail))) i = _
      rw [get_add,g.first,get_gate,h.2.first,law.next _ _ _ _ hw]
      cases a <;> cases b <;> simp [m.1.1,m.1.2]

end Burnside.Sweep

end Burnside5
