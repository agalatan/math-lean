-- Burnside5/Core/TValidateCore.lean
import Burnside5.Core.TWords

namespace Burnside5

/-!
Semantic validation of the relators used by a coset certificate. Words are
evaluated in the group directly. Cancellation, fifth-power shortening,
cyclic stripping, inversion and rotation preserve the required equalities.
-/

namespace Burnside.TC.Validation
variable {G : Type*} [Group G]

theorem ev_append (f : ℕ → G) (a b : Word) :
    eval f (a ++ b) = eval f a * eval f b := by simp [eval]

theorem ev_cons (f : ℕ → G) (t : ℕ) (u : Word) :
    eval f (t::u) = letter f t * eval f u := by simp [eval]

theorem ev_nil (f : ℕ → G) : eval f [] = 1 := rfl
theorem ev_single (f : ℕ → G) (t : ℕ) : eval f [t] = letter f t := by simp [eval]

theorem opposite (f : ℕ → G) (t : ℕ) :
    letter f (invL t) = (letter f t)⁻¹ := by
  unfold invL letter
  by_cases h : t % 2 = 0
  · have h' : (t+1)%2 ≠ 0 := by omega
    rw [ite_eq_left h, ite_eq_right h', ite_eq_left h, show (t+1)/2 = t/2 by omega]
  · have h' : (t-1)%2 = 0 := by omega
    rw [ite_eq_right h, ite_eq_left h', ite_eq_right h, inv_inv, show (t-1)/2 = t/2 by omega]

def inverse (u : Word) : Word := u.reverse.map invL

theorem ev_inv (f : ℕ → G) (u : Word) :
    eval f (inverse u) = (eval f u)⁻¹ := by
  induction u with
  | nil => simp [inverse, eval]
  | cons a u ih =>
    rw [show inverse (a::u) = inverse u ++ [invL a] by simp [inverse], ev_append,
      ev_single, opposite, ih, ev_cons, mul_inv_rev]

def conjW (a b : Word) := inverse b ++ a ++ b
def commW (a b : Word) := inverse a ++ conjW a b

theorem ev_conj (f : ℕ → G) (a b : Word) :
    eval f (conjW a b) = cj (eval f a) (eval f b) := by
  rw [conjW,ev_append,ev_append,ev_inv]; rfl

theorem ev_comm (f : ℕ → G) (a b : Word) :
    eval f (commW a b) = cm (eval f a) (eval f b) := by
  rw [commW,ev_append,ev_inv,ev_conj]; rfl

def push (shorten : Bool) (t : ℕ) (w : Word) : Word :=
  match w with
  | [] => [t]
  | u::v =>
    if u = invL t then v else
      if shorten && u == t && v.head? == some t then
        invL t :: invL t :: v.tail
      else t::u::v

def compress (shorten : Bool) : Word → Word
  | [] => []
  | t::w => push shorten t (compress shorten w)

private theorem power3 (five : Five G) (z : G) : z⁻¹ * z⁻¹ = z * z * z := by
  rw [← mul_inv_rev]
  apply inv_eq_of_mul_eq_one_right
  simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using five z

theorem ev_push (five : Five G) (f : ℕ → G) (s : Bool) (t : ℕ) (w : Word) :
    eval f (push s t w) = letter f t * eval f w := by
  cases w with
  | nil => simp [push,eval]
  | cons u v =>
    unfold push
    by_cases h : u = invL t
    · simp [h,ev_cons,opposite]
    · simp only [ite_eq_right h]
      split
      · next h' =>
        simp only [Bool.and_eq_true,beq_iff_eq] at h'
        obtain ⟨⟨_,rfl⟩,hv⟩ := h'
        cases v with
        | nil => simp at hv
        | cons z r =>
          simp at hv
          subst z
          simp only [List.tail_cons, ev_cons, opposite]
          rw [←mul_assoc, power3 five]
          simp [mul_assoc]
      · rw [ev_cons]

theorem ev_compress (five : Five G) (f : ℕ → G) (s : Bool) (w : Word) :
    eval f (compress s w) = eval f w := by
  induction w with
  | nil => rfl
  | cons t w ih => rw [compress, ev_push five, ih, ev_cons]

/-- Strip matching inverse letters on the two ends of a relator. -/
def strip : ℕ → Word → Word
  | 0, w => w
  | _+1, [] => []
  | n+1, t::w =>
    match w.reverse with
    | [] => [t]
    | u::r => if u = invL t then strip n r.reverse else t::w

theorem ev_strip (f : ℕ → G) (n : ℕ) (w : Word) (h : eval f w = 1) :
    eval f (strip n w) = 1 := by
  induction n generalizing w with
  | zero => exact h
  | succ n ih =>
    cases w with
    | nil => rfl
    | cons t w =>
      rw [strip]
      cases he : w.reverse with
      | nil =>
        have hw : w = [] := by simpa using congrArg List.reverse he
        subst w
        exact h
      | cons u r =>
        by_cases htu : u = invL t
        · simp only [ite_eq_left htu]
          apply ih
          have hw : w = r.reverse ++ [u] := by simpa using congrArg List.reverse he
          rw [ev_cons, hw, ev_append, ev_single, htu, opposite] at h
          calc
            _ = (letter f t)⁻¹ * (letter f t * (eval f r.reverse * (letter f t)⁻¹)) *
                letter f t := by group
            _ = 1 := by rw [h]; simp
        · simp only [ite_eq_right htu]
          exact h

def baseWord (s : Bool) (w : Word) : Word := strip w.length (compress s w)

theorem ev_base (five : Five G) (f : ℕ → G) (s : Bool) (w : Word)
    (h : eval f w = 1) : eval f (baseWord s w) = 1 :=
  ev_strip f _ _ ((ev_compress five f s w).trans h)

def fifth (w : Word) : Word := w ++ w ++ w ++ w ++ w

def rotations (w : Word) : List Word :=
  (List.range w.length).map fun i => w.drop i ++ w.take i

theorem ev_rotations (f : ℕ → G) {w z : Word} (h : eval f w = 1)
    (hz : z ∈ rotations w) : eval f z = 1 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
  have he : eval f (w.take i) * eval f (w.drop i) = 1 := by
    rwa [← ev_append, List.take_append_drop]
  rw [ev_append, eq_inv_of_mul_eq_one_left he, mul_inv_cancel]

def allRels (s : Bool) (base : List Word) : List Word :=
  base.flatMap fun w => let z := baseWord s w; rotations z ++ rotations (inverse z)

def allowed (pool : List Word) (w : Word) : Bool :=
  w == fifth (w.take (w.length / 5)) || pool.contains w

theorem allowed_sound (five : Five G) (f : ℕ → G) {s : Bool} {base : List Word}
    (h : ∀ w ∈ base, eval f w = 1) {w : Word} (hw : allowed (allRels s base) w) :
    eval f w = 1 := by
  rw [allowed,Bool.or_eq_true] at hw
  rcases hw with he | hm
  · have h' := beq_iff_eq.mp he
    conv => lhs; arg 2; rw [h']
    simpa only [fifth,ev_append,pow_succ,pow_zero,one_mul] using
      five (eval f (w.take (w.length / 5)))
  · obtain ⟨a,ha,hr⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp hm)
    have h' := ev_base five f s a (h a ha)
    rcases List.mem_append.mp hr with h₁ | h₂
    · exact ev_rotations f h' h₁
    · exact ev_rotations f (by rw [ev_inv,h',inv_one]) h₂

end Burnside.TC.Validation

end Burnside5
