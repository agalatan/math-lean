-- Burnside5/Core/Counts.lean
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

namespace Burnside5

/-! Counting the nonzero directions in the projective line over the field of
five elements. Direction 0 denotes the distinguished direction y. -/
namespace Burnside.Counts
open Finset

def lines (c : Fin 6 → ℕ) (k : ℕ) : Finset (Fin 6) :=
  univ.filter fun i => k ≤ c i

@[simp] theorem mem_lines {c : Fin 6 → ℕ} {k : ℕ} {i : Fin 6} :
    i ∈ lines c k ↔ k ≤ c i := by simp [lines]

private theorem threshold (c : Fin 6 → ℕ) (k m : ℕ) :
    (∑ i, if k ≤ c i then m else 0) = (lines c k).card * m := by
  rw [← sum_filter (fun i => k ≤ c i) (fun _ => m),sum_const]
  simp [lines]

theorem layers (c : Fin 6 → ℕ) (ns : ∀ i, c i ≠ 1) :
    (lines c 1).card * 2 + (lines c 3).card + (lines c 4).card ≤ ∑ i, c i := by
  have h : (∑ i, ((if 1 ≤ c i then 2 else 0) +
      (if 3 ≤ c i then 1 else 0) + (if 4 ≤ c i then 1 else 0))) ≤ ∑ i, c i := by
    apply sum_le_sum
    intro i _
    have := ns i
    split_ifs <;> omega
  simpa only [sum_add_distrib,threshold,Nat.mul_one] using h

theorem eleven_or_exception (z : ℕ) (c : Fin 6 → ℕ)
    (ns : ∀ i, c i ≠ 1)
    (missing : ∀ i, i ≠ 0 → c i = 0 → 1 ≤ z)
    (four : 4 ≤ (lines c 1).card)
    (absent : c 0 = 0 → 5 ≤ (lines c 1).card)
    (excess : (lines c 1).card = 4 → 0 < c 0 →
      (∃ i, 4 ≤ c i) ∨ (∃ i j, i ≠ j ∧ 3 ≤ c i ∧ 3 ≤ c j)) :
    11 ≤ z + ∑ i, c i ∨ (z = 0 ∧ c 0 = 0 ∧ ∀ i, i ≠ 0 → c i = 2) := by
  have lo := layers c ns
  have small (hy : 0 < c 0) (hs : (lines c 1).card ≤ 5) : 1 ≤ z := by
    by_contra hz
    have all : lines c 1 = univ := by
      apply eq_univ_of_forall
      intro i
      rw [mem_lines]
      by_cases hi : i = 0
      · rw [hi]; exact hy
      have := missing i hi
      omega
    rw [all,card_univ,Fintype.card_fin] at hs
    omega
  apply or_iff_not_imp_left.mpr
  intro bound
  have many : 5 ≤ (lines c 1).card := by
    by_contra hh
    have hy : 0 < c 0 := Nat.pos_of_ne_zero (fun h => hh (absent h))
    have := small hy (by omega)
    rcases excess (by omega) hy with ⟨i,hi⟩|⟨i,j,ne,hi,hj⟩
    · have a : 0 < (lines c 3).card := card_pos.mpr ⟨i,mem_lines.mpr (by omega)⟩
      have b : 0 < (lines c 4).card := card_pos.mpr ⟨i,mem_lines.mpr hi⟩
      omega
    · have a : 1 < (lines c 3).card :=
        one_lt_card.mpr ⟨i,mem_lines.mpr hi,j,mem_lines.mpr hj,ne⟩
      omega
  refine ⟨by omega,?_,?_⟩
  · by_contra hn
    have := small (by omega) (by omega)
    omega
  · intro i hi
    have := missing i hi
    have := ns i
    by_contra hh
    have a : 0 < (lines c 3).card := card_pos.mpr ⟨i,mem_lines.mpr (by omega)⟩
    omega

theorem eleven (z : ℕ) (c : Fin 6 → ℕ)
    (ns : ∀ i, c i ≠ 1)
    (missing : ∀ i, i ≠ 0 → c i = 0 → 1 ≤ z)
    (four : 4 ≤ (lines c 1).card)
    (absent : c 0 = 0 → 5 ≤ (lines c 1).card)
    (excess : (lines c 1).card = 4 → 0 < c 0 →
      (∃ i, 4 ≤ c i) ∨ (∃ i j, i ≠ j ∧ 3 ≤ c i ∧ 3 ≤ c j))
    (extra : c 0 = 0 → z = 0 → ∃ i, 3 ≤ c i) :
    11 ≤ z + ∑ i, c i := by
  rcases eleven_or_exception z c ns missing four absent excess with h|⟨hz,hy,other⟩
  · exact h
  obtain ⟨i,h⟩ := extra hy hz
  by_cases hi : i = 0
  · rw [hi,hy] at h
    omega
  · rw [other i hi] at h
    omega

end Burnside.Counts

end Burnside5
