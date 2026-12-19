-- group-betti/GroupBetti/Overlap.lean
import Mathlib.Tactic.Group
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/-! # Separation of a translated path from itself
The deterministic part of Lemma 8. The forbidden configurations use a bounded number
of indices, even when the translate is chosen after seeing the path. -/

namespace GroupBetti.MW.Overlap

open Finset
open scoped Classical
variable {G : Type*} [Group G]

/-- Displacement between vertices, with no restriction on the orientation. -/
def seg (P : ℕ → G) (i j : ℕ) := (P i)⁻¹ * P j

/-- Unique translate which could account for the sighting with label a. -/
def shift (P : ℕ → G) (y : G) (j i : ℕ) (a : G) := P j * y * a⁻¹ * (P i)⁻¹

def FixedPair (P : ℕ → G) (y : G) (t j k : ℕ) (a b : G) : Prop :=
  j + t ≤ k ∧ seg P j k = y * a⁻¹ * b * y⁻¹

/-- A distant pair with a common nontrivial translate. The reversed, nearly
coincident case is left out since its second start is close to the first witness. -/
def BadPair (P : ℕ → G) (y : G) (t B : ℕ) (len : G → ℕ)
    (j k i l : ℕ) (a b : G) : Prop :=
  j + 4*t < k ∧ shift P y j i a = shift P y k l b ∧
  shift P y k l b ≠ 1 ∧ len (shift P y k l b) ≤ B ∧
  ¬ (i < k + t ∧ k < i + t)

def GoodFixed (P : ℕ → G) (y : G) (n t : ℕ) (E : Finset G) : Prop :=
  ∀ j ≤ n, ∀ k ≤ n, ∀ a ∈ E, ∀ b ∈ E, ¬ FixedPair P y t j k a b

def GoodSelf (P : ℕ → G) (y : G) (n t B : ℕ) (D : Finset G) (len : G → ℕ) : Prop :=
  ∀ j ≤ n, ∀ k ≤ n, ∀ i ≤ n, ∀ l ≤ n, ∀ a ∈ D, ∀ b ∈ D,
    ¬ BadPair P y t B len j k i l a b

theorem shift_eq {P : ℕ → G} {y g a : G} {j i : ℕ}
    (h : P j * y = g * P i * a) : shift P y j i a = g := by
  unfold shift
  rw [h]
  group

theorem fixed_hits (P : ℕ → G) (y : G) (n t : ℕ) (E : Finset G)
    (_ht : 1 ≤ t) (hgood : GoodFixed P y n t E) (g : G) :
    ((range (n+1)).filter fun j => ∃ a ∈ E, P j * y = g * a).card ≤ t := by
  let S := (range (n+1)).filter fun j => ∃ a ∈ E, P j * y = g * a
  change S.card ≤ t
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h]
  let j := S.min' h
  have hj : j ∈ S := S.min'_mem h
  obtain ⟨hj',a,ha,hja⟩ := mem_filter.mp hj
  have sub : S ⊆ Ico j (j+t) := by
    intro k hk
    refine mem_Ico.mpr ⟨S.min'_le k hk, ?_⟩
    obtain ⟨hk',b,hb,hkb⟩ := mem_filter.mp hk
    by_contra! hkt
    apply hgood j (Nat.le_of_lt_succ (mem_range.mp hj')) k
      (Nat.le_of_lt_succ (mem_range.mp hk')) a ha b hb
    refine ⟨hkt, ?_⟩
    unfold seg
    rw [eq_mul_inv_of_mul_eq hja, eq_mul_inv_of_mul_eq hkb]
    group
  exact (card_le_card sub).trans (by rw [Nat.card_Ico]; omega)

/-- For the earliest hit j, fix a witness i. Every hit later than j+4t
must be within t of i. These two intervals already give the desired bound. -/
theorem self_hits (P : ℕ → G) (y : G) (n t B : ℕ) (D : Finset G) (len : G → ℕ)
    (_ht : 1 ≤ t) (hgood : GoodSelf P y n t B D len) (g : G)
    (hg : g ≠ 1) (hB : len g ≤ B) :
    ((range (n+1)).filter fun j => ∃ i ≤ n, ∃ a ∈ D, P j * y = g * P i * a).card ≤
      2 * (4 * t + 1) := by
  let S := (range (n+1)).filter fun j => ∃ i ≤ n, ∃ a ∈ D, P j * y = g * P i * a
  change S.card ≤ _
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h]
  let j := S.min' h
  have hj : j ∈ S := S.min'_mem h
  obtain ⟨hj',i,hi,a,ha,hja⟩ := mem_filter.mp hj
  have sub : S ⊆ Ico j (j+4*t+1) ∪ Ico (i-t) (i+t) := by
    intro k hk
    have hjk : j ≤ k := S.min'_le k hk
    obtain ⟨hk',l,hl,b,hb,hkb⟩ := mem_filter.mp hk
    refine mem_union.mpr ?_
    by_cases hkt : j + 4*t < k
    · right
      have hnear : i < k+t ∧ k < i+t := by
        by_contra hneg
        apply hgood j (Nat.le_of_lt_succ (mem_range.mp hj')) k
          (Nat.le_of_lt_succ (mem_range.mp hk')) i hi l hl a ha b hb
        unfold BadPair
        rw [shift_eq hja, shift_eq hkb]
        exact ⟨hkt,rfl,hg,hB,hneg⟩
      exact mem_Ico.mpr ⟨by omega, hnear.2⟩
    · exact Or.inl (mem_Ico.mpr ⟨hjk, by omega⟩)
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  rw [Nat.card_Ico, Nat.card_Ico]
  omega

end GroupBetti.MW.Overlap
