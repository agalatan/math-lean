import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FinCases

/-!
# Sharpness of the four-shift budget

codex-2f29. Words are read from left to right. In permutation notation
the leftmost letter acts first and is the rightmost permutation factor.
-/

namespace Wheel125.Sharpness

inductive Letter where
  | A | invA | T

open Letter

abbrev State := Fin 5 × Bool
abbrev Word := List Letter

def shift : Letter → Fin 5
  | A => 1
  | invA => 4
  | T => 0

def signal : Letter → Fin 5 → Bool
  | T, i => decide (i = 2 ∨ i = 3)
  | _, _ => false

def perm (l : Letter) : Equiv.Perm State where
  toFun p := (p.1 + shift l, p.2 ^^ signal l p.1)
  invFun p := (p.1 - shift l, p.2 ^^ signal l (p.1 - shift l))
  left_inv := by
    rintro ⟨i,b⟩
    simp only [add_sub_cancel_right, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  right_inv := by
    rintro ⟨i,b⟩
    simp only [sub_add_cancel, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

def action : Word → Equiv.Perm State
  | [] => 1
  | l :: w => action w * perm l

theorem action_append (u v : Word) : action (u ++ v) = action v * action u := by
  induction u with
  | nil => simp [action]
  | cons l u ih => simp only [List.cons_append, action, ih, mul_assoc]

def delta : Word → Fin 5
  | [] => 0
  | l :: w => shift l + delta w

def flick : Word → Fin 5 → Bool
  | [], _ => false
  | l :: w, i => signal l i ^^ flick w (i + shift l)

theorem eval (w : Word) (i : Fin 5) (b : Bool) :
    action w (i,b) = (i + delta w, b ^^ flick w i) := by
  induction w generalizing i b with
  | nil => simp only [action, Equiv.Perm.one_apply, delta, add_zero, flick, Bool.xor_false]
  | cons l w ih =>
    rw [action, Equiv.Perm.mul_apply]
    change action w (i + shift l, b ^^ signal l i) = _
    rw [ih, delta, flick, add_assoc, Bool.xor_assoc]

def parity (f : Fin 5 → Bool) : Bool :=
  f 0 ^^ (f 1 ^^ (f 2 ^^ (f 3 ^^ f 4)))

private def table (a b c d e : Bool) : Fin 5 → Bool
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e

private theorem tabulate (f : Fin 5 → Bool) : table (f 0) (f 1) (f 2) (f 3) (f 4) = f := by
  funext i
  fin_cases i <;> rfl

private theorem parity_step (l : Letter) (f : Fin 5 → Bool) :
    parity (fun i => signal l i ^^ f (i + shift l)) = parity f := by
  rw [← tabulate f]
  generalize f 0 = a, f 1 = b, f 2 = c, f 3 = d, f 4 = e
  cases l <;> revert a b c d e <;> decide

theorem parity_even (w : Word) : parity (flick w) = false := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    exact (parity_step l (flick w)).trans ih

def circuit (f : Fin 5 → Bool) (i d : Fin 5) : Bool :=
  f i ^^ (f (i+d) ^^ (f (i+d+d) ^^ (f (i+d+d+d) ^^ f (i+d+d+d+d))))

set_option maxHeartbeats 1500000 in
private theorem circuit_eq (f : Fin 5 → Bool) (i k : Fin 5) (hk : k ≠ 0) :
    circuit f i k = parity f := by
  rw [← tabulate f]
  generalize f 0 = a, f 1 = b, f 2 = c, f 3 = d, f 4 = e
  revert i k
  revert a b c d e
  decide

theorem fifth_nonzero (w : Word) (h : delta w ≠ 0) : action w ^ 5 = 1 := by
  ext ⟨i,b⟩ : 1
  have hc := (circuit_eq (flick w) i _ h).trans (parity_even w)
  have he : ∀ i d : Fin 5, i+d+d+d+d+d = i := by decide
  simp only [pow_succ, pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, eval,
    Bool.xor_assoc, he]
  unfold circuit at hc
  rw [hc, Bool.xor_false]

def weight : Letter → ℕ
  | T => 0
  | _ => 1

/-- Count both orientations of A. There is no bound on occurrences of T. -/
def cost : Word → ℕ
  | [] => 0
  | l :: w => weight l + cost w

theorem cost_append (u v : Word) : cost (u ++ v) = cost u + cost v := by
  induction u with
  | nil => simp [cost]
  | cons l u ih => simp only [List.cons_append, cost, ih, Nat.add_assoc]

theorem delta_append (u v : Word) : delta (u ++ v) = delta u + delta v := by
  induction u with
  | nil => simp [delta]
  | cons l u ih => simp only [List.cons_append, delta, ih, add_assoc]

private theorem short_shifts (w : Word) :
    (cost w = 0 → delta w = 0) ∧ (cost w ≤ 1 → delta w = 0 ∨ delta w = 1 ∨ delta w = 4) := by
  induction w with
  | nil => simp [delta]
  | cons l w ih =>
    cases l with
    | T => simpa [delta, cost, shift, weight] using ih
    | A =>
      simp only [delta, cost, shift, weight]
      constructor
      · omega
      · intro h
        rw [ih.1 (by omega), add_zero]
        exact Or.inr (Or.inl rfl)
    | invA =>
      simp only [delta, cost, shift, weight]
      constructor
      · omega
      · intro h
        rw [ih.1 (by omega), add_zero]
        exact Or.inr (Or.inr rfl)

private theorem visit (w : Word) (i : Fin 5) (h : flick w i = true) :
    ∃ u v : Word, w = u ++ T :: v ∧ (i + delta u = 2 ∨ i + delta u = 3) := by
  induction w generalizing i with
  | nil => simp [flick] at h
  | cons l w ih =>
    cases e : signal l i with
    | true =>
      cases l <;> simp [signal] at e
      exact ⟨[], w, rfl, by simpa [delta] using e⟩
    | false =>
      rw [flick, e, Bool.false_xor] at h
      obtain ⟨u,v,huv,hd⟩ := ih _ h
      exact ⟨l :: u, v, by rw [huv]; rfl, by simpa only [delta, add_assoc] using hd⟩

/-- Reaching a live toggle and returning costs at least four shifts. -/
theorem return_cost (w : Word) (h : delta w = 0) (e : flick w 0 = true) :
    4 ≤ cost w := by
  obtain ⟨u,v,rfl,hu⟩ := visit w 0 e
  simp only [zero_add] at hu
  simp only [delta_append, delta, shift, zero_add] at h
  simp only [cost_append, cost, weight, Nat.zero_add]
  have hv : delta v = 2 ∨ delta v = 3 := by
    have help : ∀ i j : Fin 5, i + j = 0 → (i = 2 ∨ i = 3) → j = 2 ∨ j = 3 := by decide
    exact help _ _ h hu
  have two : ∀ z : Word, delta z = 2 ∨ delta z = 3 → 2 ≤ cost z := by
    intro z hz
    by_contra ht
    have incompatible : ∀ i : Fin 5, (i = 2 ∨ i = 3) → (i = 0 ∨ i = 1 ∨ i = 4) → False :=
      by decide
    exact incompatible _ hz ((short_shifts z).2 (by omega))
  exact Nat.add_le_add (two _ hu) (two _ hv)

theorem fifth_base (w : Word) (h : cost w ≤ 3) :
    (action w ^ 5) (0,false) = (0,false) := by
  by_cases e : delta w = 0
  · have hb : flick w 0 = false := by
      cases eq : flick w 0 with
      | false => rfl
      | true => have := return_cost w e eq; omega
    have hf : action w (0,false) = (0,false) := by rw [eval, e, hb]; rfl
    simp only [pow_succ, pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, hf]
  · rw [fifth_nonzero w e, Equiv.Perm.one_apply]

theorem inverse_A : perm invA = (perm A)⁻¹ := by
  ext ⟨i,b⟩ : 1
  fin_cases i <;> rfl

theorem involution_T : perm T ^ 2 = 1 := by
  ext ⟨i,b⟩ : 1
  fin_cases i <;> cases b <;> rfl

theorem fifth_A : perm A ^ 5 = 1 := by
  simpa only [action, one_mul] using fifth_nonzero [A] (by decide)

theorem fifth_invA_T : (perm T * perm invA) ^ 5 = 1 := by
  simpa only [action, one_mul] using fifth_nonzero [invA,T] (by decide)

def witness : Word := [A,A,T,T,T,T,T,invA,invA]

theorem sharp : cost witness = 4 ∧ action witness (0,false) = (0,true) := by
  constructor <;> rfl

theorem sharp_power : ((perm invA ^ 2 * perm T ^ 5 * perm A ^ 2) (0,false)) = (0,true) := by
  rfl

def fixesBase : Subgroup (Equiv.Perm State) where
  carrier := {g | g (0,false) = (0,false)}
  mul_mem' := by
    intro g h hg hh
    change (g*h) (0,false) = (0,false)
    rw [Equiv.Perm.mul_apply, show h (0,false) = _ from hh]
    exact hg
  one_mem' := rfl
  inv_mem' := by
    intro g hg
    change g⁻¹ (0,false) = (0,false)
    exact (g.symm_apply_eq).mpr (Eq.symm hg)

def powers (r : ℕ) : Subgroup (Equiv.Perm State) :=
  Subgroup.closure ((fun w : Word => action w ^ 5) '' {w | cost w ≤ r})

theorem short_fixed : powers 3 ≤ fixesBase := by
  unfold powers
  apply (Subgroup.closure_le fixesBase).mpr
  rintro _ ⟨w, hw, rfl⟩
  exact fifth_base w hw

/-- A conjugated T has cost four and its fifth lies outside the subgroup
generated by all based fifths of words costing at most three. -/
theorem strict : action witness ∈ powers 4 ∧ action witness ∉ powers 3 := by
  constructor
  · apply Subgroup.subset_closure
    refine ⟨[A,A,T,invA,invA], show 4 ≤ 4 from le_rfl, ?_⟩
    ext ⟨i,b⟩ : 1
    fin_cases i <;> cases b <;> rfl
  · intro hm
    have eq : action witness (0,false) = (0,false) := short_fixed hm
    rw [sharp.2] at eq
    contradiction

end Wheel125.Sharpness

#print axioms Wheel125.Sharpness.fifth_nonzero
#print axioms Wheel125.Sharpness.fifth_base
#print axioms Wheel125.Sharpness.inverse_A
#print axioms Wheel125.Sharpness.involution_T
#print axioms Wheel125.Sharpness.fifth_A
#print axioms Wheel125.Sharpness.fifth_invA_T
#print axioms Wheel125.Sharpness.sharp
#print axioms Wheel125.Sharpness.sharp_power
#print axioms Wheel125.Sharpness.strict
