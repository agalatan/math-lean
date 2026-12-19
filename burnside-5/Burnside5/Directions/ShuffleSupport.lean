-- Burnside5/Directions/ShuffleSupport.lean
import Std

namespace Burnside5

/-! A triangular certificate for the primitive leading tensors used in the
    two-generator Magnus calculation. Words are binary, coded with a leading
    1. The proof of uniqueness below is over the shuffle equations directly. -/
namespace Burnside.ShuffleSupport
abbrev Word := List (Fin 2)

def code (w : Word) : Nat := w.foldl (fun n i => 2*n+i.val) 1
def digits (n : Nat) : Word :=
  if _h : n < 2 then [] else digits (n/2) ++ [⟨n%2, Nat.mod_lt _ (by decide)⟩]
termination_by n
decreasing_by omega

def lyn (w : Word) : Bool :=
  !w.isEmpty && (List.range (w.length-1)).all (fun i => decide (w < w.drop (i+1)))

def kept (w : Word) : Bool :=
  let v := w.take (w.length / 5)
  lyn w || (lyn v && w == (v ++ v ++ v ++ v ++ v))

/-- Multiplicity is essential, including for shuffles of two equal words. -/
def shuffle : Word → Word → List Word
  | [], v => [v]
  | u, [] => [u]
  | a::u, b::v =>
    (shuffle u (b::v)).map (a :: ·) ++ (shuffle (a::u) v).map (b :: ·)
termination_by u v => u.length + v.length
decreasing_by all_goals simp <;> omega

def row (u v : Word) : List Nat := (shuffle u v).map code

def pivot (i : Nat) (w : Word) (j : Nat) : Bool :=
  let a := w.take j
  let b := w.drop j
  let R := row a b
  !a.isEmpty && !b.isEmpty && R.all (fun r => decide (r ≤ i)) && (R.count i % 5 != 0)

def checked (i : Nat) : Bool :=
  let w := digits i
  i < 2 || (code w == i && (kept w || (List.range w.length).any (pivot i w)))

theorem coverage : ∀ i : Fin 2048, checked i.val = true := by native_decide

def dimensions : List Nat :=
  (List.range 10).map fun d =>
    ((List.range (2^(d+1))).filter fun j => kept (digits (2^(d+1)+j))).length

theorem dimension_counts : dimensions = [2,1,2,3,8,9,18,30,56,100] := by native_decide

theorem isolate (f : Nat → Nat) (i : Nat)
    (prev : ∀ j, j < i → f j = 0)
    (R : List Nat) (bound : ∀ r ∈ R, r ≤ i) :
    (R.map f).sum = R.count i * f i := by
  induction R with
  | nil => simp
  | cons a t ih =>
    have le := bound a (by simp)
    have h := ih (fun r hr => bound r (by simp [hr]))
    by_cases e : a = i
    · subst a
      simp [h, Nat.add_mul, Nat.add_comm]
    · have z := prev a (by omega)
      simp [h, e, z]

theorem cancel (m c : Nat) (hc : c < 5) (hm : m%5 ≠ 0)
    (h : m*c%5 = 0) : c = 0 := by
  have t : ∀ u v : Fin 5, u.val ≠ 0 → u.val*v.val%5 = 0 → v.val = 0 := by decide
  rw [Nat.mul_mod, Nat.mod_eq_of_lt hc] at h
  exact t ⟨m%5, Nat.mod_lt _ (by decide)⟩ ⟨c,hc⟩ hm h

/-- No nonzero primitive of a fixed positive degree at most ten can
    vanish on all retained words. For a homogeneous tensor, extend
    the coefficients by zero away from that degree, with codes 0 and
    1 also assigned zero. -/
theorem separates (f : Nat → Nat) (res : ∀ i, f i < 5)
    (empty : ∀ i, i < 2 → f i = 0)
    (rows : ∀ a b : Word, a ≠ [] → b ≠ [] → ((row a b).map f).sum % 5 = 0)
    (lead : ∀ i, 2 ≤ i → i < 2048 → kept (digits i) = true → f i = 0)
    (i : Nat) (hi : i < 2048) : f i = 0 := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i < 2
    · exact empty i h
    have H := coverage ⟨i,hi⟩
    simp [checked,h] at H
    rcases H.2 with good | ⟨j,_,hj⟩
    · exact lead i (by omega) hi good
    simp [pivot] at hj
    obtain ⟨⟨⟨ha,hb⟩,le⟩,nz⟩ := hj
    have E := rows ((digits i).take j) ((digits i).drop j) (by simpa using ha) (by simpa using hb)
    rw [isolate f i (fun r hr => ih r hr (by omega)) _ le] at E
    exact cancel _ _ (res i) nz E

end Burnside.ShuffleSupport

end Burnside5
