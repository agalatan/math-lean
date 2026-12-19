-- Burnside5/Core/TCheck.lean
import Burnside5.Core.TWords
import Burnside5.Core.TDecode

namespace Burnside5

/-!
A trace is untrusted. We check right coset deductions in order.
An invalid instruction inserts a harmless reflexive edge. Only checked
paths with the requested labels or a complete checked covering can be used.
-/
namespace Burnside.TC
open Square.Certificate
variable {G : Type*} [Group G] {f : ℕ → G} {H : Subgroup G} {r : ℕ → Word}

def fetch (A : Array Word) (i : ℕ) := A[i]?.getD []
def trivialEdge : Arrow := (0,8,0)
def backwards (e : Arrow) : Arrow :=
  if e.2.1 = 8 then (e.2.2,8,e.1)
  else if invL e.2.1 = 8 then trivialEdge
  else (e.2.2,invL e.2.1,e.1)
def readEdge (A : Array Arrow) (i : ℕ) :=
  let e := A[i/2]?.getD trivialEdge
  if i%2 = 0 then e else backwards e

def walk (A : Array Arrow) (dst : ℕ) : ℕ → List ℕ → Option Word
  | s, [] => if s = dst then some [] else none
  | s, i :: is =>
    let e := readEdge A i
    if e.1 = s then (walk A dst e.2.2 is).map (asWord e.2.1 ++ ·) else none

theorem eval_cat (f : ℕ → G) (a b : Word) :
    eval f (a ++ b) = eval f a * eval f b := by simp [eval]

theorem letter_inv (f : ℕ → G) (a : ℕ) : letter f (invL a) = (letter f a)⁻¹ := by
  have t : invL a / 2 = a / 2 := by unfold invL; split <;> omega
  unfold letter
  rw [t]
  have z : invL a % 2 = 0 ↔ ¬a % 2 = 0 := by unfold invL; split <;> omega
  simp only [z]; split <;> simp_all

theorem good_nil : Sound f H r trivialEdge := by
  simpa [Sound, trivialEdge, asWord, eval] using Edge.same H (eval f (r 0))

theorem good_rev {e : Arrow} (h : Sound f H r e) : Sound f H r (backwards e) := by
  unfold backwards
  split
  next hl =>
    simpa [Sound, asWord, hl, eval] using Edge.back h
  split
  · exact good_nil
  next hl hi =>
    simpa [Sound, asWord, hl, hi, eval, letter_inv] using Edge.back h

def Good (f : ℕ → G) (H : Subgroup G) (r : ℕ → Word) (A : Array Arrow) :=
  ∀ e ∈ A, Sound f H r e

theorem read_sound {A : Array Arrow} (h : Good f H r A) (i : ℕ) :
    Sound f H r (readEdge A i) := by
  have t : Sound f H r (A[i/2]?.getD trivialEdge) := by
    cases e : A[i/2]? with
    | none => exact good_nil
    | some a =>
      obtain ⟨k,rfl⟩ := Array.getElem?_eq_some_iff.mp e
      exact h _ (Array.getElem_mem k)
  simp only [readEdge]
  split
  · exact t
  · exact good_rev t

theorem walk_sound {A : Array Arrow} (h : Good f H r A) (d : ℕ) {s : ℕ} {p w : List ℕ}
    (hw : walk A d s p = some w) : Edge H (eval f (r s)) (eval f w) (eval f (r d)) := by
  induction p generalizing s w with
  | nil =>
    simp only [walk] at hw
    split at hw
    next t =>
      cases hw
      subst s
      simpa [eval] using Edge.same H (eval f (r d))
    contradiction
  | cons i l ih =>
    simp only [walk] at hw
    split at hw
    next t =>
      obtain ⟨u,e,rfl⟩ := Option.map_eq_some_iff.mp hw
      subst s
      rw [eval_cat]
      exact Edge.tr (read_sound h i) (ih e)
    contradiction

def cancels : Word → Bool
  | [] => true
  | [a,b] => invL a == b
  | _ => false

theorem cancel_ok (f : ℕ → G) {w : Word} (h : cancels w) : eval f w = 1 := by
  unfold cancels at h
  split at h
  · simp [eval]
  next a b =>
    rw [← beq_iff_eq.mp h]
    simp [eval,letter_inv]
  contradiction

def valid (D : Data) (A : Array Arrow) (i : Instruction) : Bool :=
  let a := i.e.1
  let l := asWord i.e.2.1
  let b := i.e.2.2
  if i.kind = 0 then fetch D.reps a ++ l == fetch D.reps b
  else if i.kind = 2 then
    match walk A a 0 i.refs with
    | none => false
    | some w => b == 0 && D.sub.contains (w ++ l)
  else
    match walk A a b i.refs with
    | none => false
    | some w => if i.kind = 1 then cancels (l ++ w)
                else (l ++ w) == fetch D.rels (i.kind-3)

structure Premises (D : Data) (f : ℕ → G) (H : Subgroup G) : Prop where
  base : fetch D.reps 0 = []
  rel : ∀ w ∈ D.rels, eval f w = 1
  sub : ∀ w ∈ D.sub, eval f w ∈ H

theorem fetch_rel {D : Data} (p : Premises D f H) (i : ℕ) :
    eval f (fetch D.rels i) = 1 := by
  unfold fetch
  cases e : D.rels[i]? with
  | none => simp [eval]
  | some a =>
    obtain ⟨k,rfl⟩ := Array.getElem?_eq_some_iff.mp e
    exact p.rel _ (Array.getElem_mem k)

theorem ok_step {D : Data} {A : Array Arrow} (p : Premises D f H)
    (h : Good f H (fetch D.reps) A) {i : Instruction} (t : valid D A i) :
    Sound f H (fetch D.reps) i.e := by
  simp only [valid] at t
  unfold Sound
  split at t
  · rw [← beq_iff_eq.mp t,eval_cat]
    exact Edge.lift _ _ _
  split at t
  · split at t
    · contradiction
    next w e =>
      obtain ⟨b,u⟩ := Bool.and_eq_true_iff.mp t
      have hw := walk_sound h _ e
      rw [p.base, show eval f [] = 1 by rfl] at hw
      have hu := p.sub _ (List.contains_iff_mem.mp u)
      rw [eval_cat] at hu
      rw [beq_iff_eq.mp b, p.base]
      exact Edge.seed hw hu
  split at t
  · contradiction
  next w e =>
    have v : eval f (asWord i.e.2.1 ++ w) = 1 := by
      split at t
      · exact cancel_ok f t
      · rw [beq_iff_eq.mp t]
        exact fetch_rel p _
    rw [eval_cat] at v
    rw [eq_inv_of_mul_eq_one_left v]
    exact Edge.back (walk_sound h _ e)

def replay (D : Data) : Array Arrow :=
  D.steps.foldl (fun A i => A.push (if valid D A i then i.e else trivialEdge)) #[]

theorem replay_ok {D : Data} (p : Premises D f H) : Good f H (fetch D.reps) (replay D) := by
  apply Array.foldl_induction (motive := fun _ A => Good f H (fetch D.reps) A)
  · intro e he; simp at he
  intro i A ha e he
  rcases Array.mem_push.mp he with he|rfl
  · exact ha e he
  split
  · exact ok_step p ha (by assumption)
  · exact good_nil

def targets (D : Data) : List Word :=
  let A := replay D
  D.paths.map (fun p => (walk A 0 0 p).getD [])

def edgeList (D : Data) : List Arrow :=
  let A := replay D
  D.edges.map (readEdge A)

theorem edges_sound {D : Data} (p : Premises D f H) :
    ∀ e ∈ edgeList D, Sound f H (fetch D.reps) e := by
  intro e he
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  exact read_sound (replay_ok p) i

theorem targets_sound {D : Data} (p : Premises D f H) :
    ∀ w ∈ targets D, eval f w ∈ H := by
  intro w hw
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
  cases h : walk (replay D) 0 0 i with
  | none => exact H.one_mem
  | some v =>
    have hv := walk_sound (replay_ok p) _ h
    change eval f v ∈ H
    simpa only [Edge,p.base,show eval f [] = 1 by rfl,one_mul,inv_one,mul_one] using hv

end Burnside.TC

end Burnside5
