-- Burnside5/Core/PCInduction.lean
import Burnside5.Core.FiniteWord
import Mathlib.GroupTheory.PGroup

namespace Burnside5

/-! Reduction of the table identities on all finite groups to a single
lifting assertion for the quotient by the center. -/
namespace Burnside.PC
open Subgroup

/-- A marking by the given pair, padded by identities outside 1 through 34. -/
def Good (G : Type) [Group G] (x y : G) : Prop :=
  ∃ g : ℕ → G, g 1 = x ∧ g 2 = y ∧ g 0 = 1 ∧
    (∀ i, 34 < i → g i = 1) ∧ Matches g entry

/-- The assertion to verify when lifting the table across a central extension. -/
def Step : Prop :=
  ∀ (G : Type) [Group G] (_ : Five G) (x y : G),
    Good (G ⧸ center G) (QuotientGroup.mk' (center G) x)
      (QuotientGroup.mk' (center G) y) → Good G x y

private theorem quotient_smaller (G : Type) [Group G] [Finite G] [Nontrivial G]
    (five : Five G) : Nat.card (G ⧸ center G) < Nat.card G := by
  have p : IsPGroup 5 G := fun z => ⟨1,by simpa only [pow_one] using five z⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have : Nontrivial (center G) := p.center_nontrivial
  calc
    _ = 1 * (center G).index := by rw [one_mul, index_eq_card]
    _ < Nat.card (center G) * (center G).index :=
      Nat.mul_lt_mul_of_pos_right Finite.one_lt_card index_pos
    _ = _ := (center G).card_mul_index

private theorem good_bounded (step : Step) (n : ℕ) (G : Type) [Group G] [Finite G]
    (five : Five G) (bound : Nat.card G ≤ n) (x y : G) : Good G x y := by
  induction n generalizing G with
  | zero => exact (Nat.not_lt_of_ge bound Nat.card_pos).elim
  | succ n ih =>
    rcases subsingleton_or_nontrivial G with h | h
    · exact ⟨fun _ => 1, Subsingleton.elim _ _, Subsingleton.elim _ _, rfl,
        fun _ _ => rfl, fun _ _ _ => Subsingleton.elim _ _⟩
    · apply step G five x y
      apply ih
      · exact Residual.five_of_surjective five _ (QuotientGroup.mk'_surjective (center G))
      · exact Nat.le_of_lt_succ (lt_of_lt_of_le (quotient_smaller G five) bound)

/-- Every ordered pair in every finite group of exponent dividing five
has a table marking if central lifting is valid. -/
theorem Good.of_finite (step : Step) (G : Type) [Group G] [Finite G]
    (five : Five G) (x y : G) : Good G x y :=
  good_bounded step (Nat.card G) G five le_rfl x y

theorem Good.word {G : Type} [Group G] {x y : G} (h : Good G x y)
    (five : Five G) : Words.omega x y = 1 := by
  obtain ⟨g, rfl, rfl, _, _, m⟩ := h
  exact word_on_table g five m

open Free Residual

/-- Only the individual finite quotients occur here. There is no assumption
that the intersection of their kernels has finite index. -/
theorem in_residual_of_step (step : Step) : Words.omega x y ∈ K B := by
  apply mem_K_iff_normal.mpr
  intro H _ _
  let f := QuotientGroup.mk' H
  have hf := five_of_surjective five f (QuotientGroup.mk'_surjective H)
  have e := (Good.of_finite step (B ⧸ H) hf (f x) (f y)).word hf
  rw [← Law.map_omega] at e
  exact (QuotientGroup.eq_one_iff _).mp e

end Burnside.PC

end Burnside5
