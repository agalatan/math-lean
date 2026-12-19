-- codex-2f29. Weighted counting for four maps with constrained common images.
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

namespace MarkGrowth
open Finset
variable {α : Type*}

abbrev Edge (α : Type*) := Fin 4 × α

/-- Thin points have at most two incoming arrows. The last condition is
only required in the stronger case (spacing two). -/
def Pattern (f : Edge α → α) (thin : α → Prop) (strong : Bool) : Prop :=
  ∀ (y : α) (T : Finset (Edge α)), (∀ e ∈ T, f e = y) →
    T.card ≤ 4 ∧ (thin y → T.card ≤ 2) ∧
    (T.card = 4 → ∀ e ∈ T, thin e.2) ∧
    (strong = true → T.card = 3 → ∃ e ∈ T, thin e.2)

variable [DecidableEq α]

def step (f : Edge α → α) (S : Finset α) := (univ ×ˢ S).image f

def reach (f : Edge α → α) (S : Finset α) : ℕ → Finset α
  | 0 => S
  | n+1 => step f (reach f S n)

private theorem local_sum {f : Edge α → α} {thin : α → Prop} {strong : Bool}
    (pat : Pattern f thin strong) (w : α → ℕ) (u v l r : ℕ)
    (low : ∀ x, thin x → w x = u) (high : ∀ x, ¬thin x → w x = v)
    (bounds : ∀ x, u ≤ w x ∧ w x ≤ v)
    (lo : l*(2*v) ≤ r*u) (hi : l*(4*u) ≤ r*v)
    (mid : l*(2*v + if strong then u else v) ≤ r*v)
    (y : α) (T : Finset (Edge α)) (ht : ∀ e ∈ T, f e = y) :
    l * ∑ e ∈ T, w e.2 ≤ r * w y := by
  obtain ⟨le,small,full,three⟩ := pat y T ht
  have cap (U : Finset (Edge α)) : ∑ e ∈ U, w e.2 ≤ U.card * v :=
    sum_le_card_nsmul U (fun e => w e.2) v fun e _ => (bounds e.2).2
  by_cases h : T.card ≤ 2
  · exact (Nat.mul_le_mul_left l ((cap T).trans (Nat.mul_le_mul_right v h))).trans
      (lo.trans (Nat.mul_le_mul_left r (bounds y).1))
  rw [high y (fun h1 => h (small h1))]
  by_cases q : T.card = 4
  · have eq : ∑ e ∈ T, w e.2 = 4*u := by
      calc
        _ = ∑ _e ∈ T, u := sum_congr rfl fun e he => low _ (full q e he)
        _ = _ := by simp [q]
    rwa [eq]
  have ht3 : T.card = 3 := by omega
  apply le_trans _ mid
  apply Nat.mul_le_mul_left
  cases strong with
  | false =>
    have := cap T
    rw [ht3] at this
    simp only [Bool.false_eq_true, ite_false]
    omega
  | true =>
    obtain ⟨e,he,he'⟩ := three rfl ht3
    rw [← sum_erase_add _ _ he, low _ he']
    have := cap (T.erase e)
    rw [card_erase_of_mem he, ht3] at this
    exact Nat.add_le_add_right this u

/-- A bound on the weight of all preimages of each point gives expansion at
every depth. Sources may already have the same image under different maps. -/
theorem weighted (f : Edge α → α) (S : Finset α) (w : α → ℕ) (u v l r : ℕ)
    (bounds : ∀ x, u ≤ w x ∧ w x ≤ v)
    (cap : ∀ (y : α) (T : Finset (Edge α)), (∀ e ∈ T, f e = y) →
      l * ∑ e ∈ T, w e.2 ≤ r * w y) (n : ℕ) :
    (4*l)^n * (u*S.card) ≤ r^n * (v*(reach f S n).card) := by
  have expand (U : Finset α) : (4*l) * ∑ x ∈ U, w x ≤ r * ∑ y ∈ step f U, w y := by
    let V := (univ : Finset (Fin 4)) ×ˢ U
    have mem : ∀ i ∈ V, f i ∈ step f U := fun i hi => mem_image_of_mem f hi
    calc
      _ = l * ∑ i ∈ V, w i.2 := by
        unfold V
        rw [sum_product]
        simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        ring
      _ = ∑ y ∈ step f U, l * ∑ i ∈ V with f i = y, w i.2 := by
        rw [← mul_sum, sum_fiberwise_of_maps_to mem]
      _ ≤ ∑ y ∈ step f U, r*w y :=
        sum_le_sum fun y _ => cap y _ fun i hi => (mem_filter.mp hi).2
      _ = _ := (mul_sum _ _ _).symm
  have walk : (4*l)^n * ∑ x ∈ S, w x ≤ r^n * ∑ y ∈ reach f S n, w y := by
    induction n with
    | zero => simp [reach]
    | succ k ih =>
      rw [reach,pow_succ',pow_succ, mul_assoc]
      apply le_trans (Nat.mul_le_mul_left _ ih)
      rw [← mul_assoc, mul_comm (4*l), mul_assoc, mul_assoc (r^k) r]
      exact Nat.mul_le_mul_left _ (expand _)
  apply le_trans _ (walk.trans _)
  · apply Nat.mul_le_mul_left
    simpa [mul_comm] using (sum_le_sum (s := S) (f := fun _ => u)
      (g := w) fun x _ => (bounds x).1)
  · apply Nat.mul_le_mul_left
    simpa [mul_comm] using (sum_le_card_nsmul (reach f S n) w v fun x _ => (bounds x).2)

theorem general (f : Edge α → α) (S : Finset α) (thin : α → Prop)
    (pat : Pattern f thin false) (n : ℕ) :
    4^n * (2*S.card) ≤ 3^n * (3*(reach f S n).card) := by
  classical
  let w (x : α) := if thin x then 2 else 3
  have b (x) : 2 ≤ w x ∧ w x ≤ 3 := by unfold w; split <;> decide
  exact weighted f S w 2 3 1 3 b (local_sum pat w 2 3 1 3
    (by intro x h; simp [w,h]) (by intro x h; simp [w,h]) b
    (by decide) (by decide) (by decide)) n

theorem spacing_two (f : Edge α → α) (S : Finset α) (thin : α → Prop)
    (pat : Pattern f thin true) (n : ℕ) :
    24^n * (12*S.card) ≤ 17^n * (17*(reach f S n).card) := by
  classical
  let w (x : α) := if thin x then 12 else 17
  have b (x) : 12 ≤ w x ∧ w x ≤ 17 := by unfold w; split <;> decide
  exact weighted f S w 12 17 6 17 b (local_sum pat w 12 17 6 17
    (by intro x h; simp [w,h]) (by intro x h; simp [w,h]) b
    (by decide) (by decide) (by decide)) n

#print axioms weighted
#print axioms general
#print axioms spacing_two
end MarkGrowth
