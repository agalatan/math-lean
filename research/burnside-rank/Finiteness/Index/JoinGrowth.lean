import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group

/-!
codex-2f29. Relative index growth in the tower of conjugates.
The five-subgroup restrictions and the rank estimate are paper inputs.
The indexing here starts with P 0 equal to the first one-color join.
-/
namespace Wheel125.JoinGrowth
open Subgroup

/-- A step of cost ten has to be followed by at least 25.
A step of cost exactly 25 has the same obligation. -/
def Allowed (u : ℕ → ℕ) (k : ℕ) : Prop :=
  (∀ i < k, u i = 10 ∨ 16 ≤ u i) ∧
  (∀ i, i + 1 < k → (u i = 10 ∨ u i = 25) → 25 ≤ u (i+1))

theorem paid (m : ℕ) (a u : ℕ → ℕ)
    (last : 0 < a (m+1))
    (chain : ∀ i < m+1, a i = u i * a (i+1))
    (rule : Allowed u (m+1)) :
    10 * 16^m ≤ a 0 ∧ (25 ≤ u 0 → 16 * 16^m ≤ a 0) := by
  induction m generalizing a u with
  | zero =>
    have h := rule.1 0 (by decide)
    have h' := Nat.mul_le_mul_left (u 0) (show 1 ≤ a 1 from last)
    rw [Nat.mul_one, ← chain 0 (by decide)] at h'
    rw [pow_zero]
    omega
  | succ m ih =>
    have tail : Allowed (fun i ↦ u (i+1)) (m+1) :=
      ⟨fun i hi ↦ rule.1 (i+1) (by omega),
       fun i hi e ↦ rule.2 (i+1) (by omega) e⟩
    obtain ⟨ha,hb⟩ := ih (fun i ↦ a (i+1)) (fun i ↦ u (i+1)) last
      (fun i hi ↦ chain (i+1) (by omega)) tail
    change 10 * 16^m ≤ a 1 at ha
    change 25 ≤ u 1 → 16 * 16^m ≤ a 1 at hb
    have pay (c : ℕ) (h : c ≤ u 0) : c * a 1 ≤ a 0 := by
      rw [chain 0 (by omega)]
      exact Nat.mul_le_mul_right _ h
    rw [pow_succ]
    constructor
    · rcases rule.1 0 (by omega) with h | h
      · have := hb (rule.2 0 (by omega) (.inl h))
        have := pay 10 h.ge
        omega
      · have := pay 16 h
        omega
    · intro hi
      by_cases h : u 0 = 25
      · have := hb (rule.2 0 (by omega) (.inr h))
        have := pay 25 hi
        omega
      · have := pay 26 (by omega)
        omega

variable {G : Type*} [Group G]

theorem tower (Q J : Subgroup G) (P : ℕ → Subgroup G) (m : ℕ)
    (pos : 0 < Q.relIndex J) (base : Q ≤ P 0) (first : 2 ≤ Q.relIndex (P 0))
    (asc : ∀ i < m+1, P i ≤ P (i+1)) (bound : ∀ i ≤ m+1, P i ≤ J)
    (rule : Allowed (fun i ↦ (P i).relIndex (P (i+1))) (m+1)) :
    20 * 16^m ≤ Q.relIndex J := by
  have le : ∀ i ≤ m+1, Q ≤ P i := by
    intro i hi
    induction i with
    | zero => exact base
    | succ i ih => exact (ih (by omega)).trans (asc i (by omega))
  have last : 0 < (P (m+1)).relIndex J := by
    rw [← relIndex_mul_relIndex Q _ J (le (m+1) le_rfl) (bound _ le_rfl)] at pos
    exact Nat.pos_of_mul_pos_left pos
  have h := (paid m (fun i ↦ (P i).relIndex J) _ last
    (fun i hi ↦ (relIndex_mul_relIndex _ _ _ (asc i hi) (bound _ hi)).symm) rule).1
  rw [← relIndex_mul_relIndex Q _ J base (bound _ (by omega))]
  have hh := Nat.mul_le_mul first h
  rw [← Nat.mul_assoc] at hh
  exact hh

theorem rank_cap (n m d : ℕ) (radius : n ≤ 41 + 2*m)
    (rank : d * (9 * 5^33) + 7 ≤ 4^(n+1)) :
    d < 20 * 16^m := by
  have cmp : 4^(n+1) < (20 * 16^m) * (9 * 5^33) := by
    calc
      _ ≤ 4^(42+2*m) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 4^42 * 16^m := by rw [Nat.pow_add, Nat.pow_mul]
      _ < (20 * (9 * 5^33)) * 16^m :=
        Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide))
      _ = _ := by rw [Nat.mul_right_comm]
  exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt ((Nat.le_add_right _ 7).trans rank) cmp)

/-- The hypotheses of a nonterminal tower contradict the finite-rank budget. -/
theorem no_delay (Q J : Subgroup G) (P : ℕ → Subgroup G) (n m : ℕ)
    (pos : 0 < Q.relIndex J) (radius : n ≤ 41 + 2*m)
    (rank : Q.relIndex J * (9 * 5^33) + 7 ≤ 4^(n+1))
    (base : Q ≤ P 0) (first : 2 ≤ Q.relIndex (P 0))
    (asc : ∀ i < m+1, P i ≤ P (i+1)) (bound : ∀ i ≤ m+1, P i ≤ J)
    (rule : Allowed (fun i ↦ (P i).relIndex (P (i+1))) (m+1)) : False :=
  (Nat.not_le_of_lt (rank_cap n m _ radius rank))
    (tower Q J P m pos base first asc bound rule)

/-- Once the normal closure has entered the target stage, it is enough
to check fifth powers of a single family of coset representatives. -/
theorem transfer (Q W : Subgroup G)
    (moved : normalClosure (Q : Set G) ≤ W)
    (reps : ∀ w : G, ∃ q ∈ normalClosure (Q : Set G), ∃ v : G, v^5 ∈ W ∧ w = q * v) :
    ∀ w : G, w^5 ∈ W := by
  intro w
  obtain ⟨q,hq,v,hv,rfl⟩ := reps w
  have diff (n : ℕ) : (q*v)^n * (v^n)⁻¹ ∈ normalClosure (Q : Set G) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := (normalClosure (Q : Set G)).mul_mem ih (Normal.conj_mem q hq (v^n))
      rw [pow_succ, pow_succ]
      convert h using 1
      group
  have h := W.mul_mem (moved (diff 5)) hv
  rwa [inv_mul_cancel_right] at h

#print axioms no_delay
#print axioms transfer

end Wheel125.JoinGrowth
