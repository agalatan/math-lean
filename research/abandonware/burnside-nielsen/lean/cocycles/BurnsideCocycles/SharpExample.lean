-- BurnsideCocycles/SharpExample.lean
import BurnsideCocycles.Sharp
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finsupp.Encodable

/-! # The bound is attained on the countable direct sum of groups of order five. -/

namespace Burnside
open Filter
open scoped lp

/-- A concrete infinite example independent of the order of the free Burnside group. -/
abbrev FiveSum := Multiplicative (ℕ →₀ ZMod 5)

theorem fiveSum_pow (g : FiveSum) : g ^ 5 = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one]
  ext i
  rw [Finsupp.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Finsupp.zero_apply]

theorem golden_sharp_example :
    Countable FiveSum ∧ Infinite FiveSum ∧ (∀ g : FiveSum, g ^ 5 = 1) ∧
    ∃ (g : FiveSum) (b : FiveSum → ℓ²(FiveSum,ℝ)) (C : ℝ), 0 < C ∧
      Mixing (regular FiveSum) ∧ Cocycle (regular FiveSum) b ∧
      (∀ᶠ h in cofinite, ‖b h‖ = C) ∧ {h | ‖b h‖ ≤ C}.Infinite ∧
      4 * ‖b g‖ ^ 2 = (5 + Real.sqrt 5) * C ^ 2 := by
  let f : ℕ → FiveSum := fun n => Multiplicative.ofAdd (Finsupp.single n (1 : ZMod 5))
  have hi : Function.Injective f :=
    Multiplicative.ofAdd.injective.comp (Finsupp.single_left_injective (by decide : (1 : ZMod 5) ≠ 0))
  have : Infinite FiveSum := Infinite.of_injective f hi
  have hc : Countable FiveSum := Multiplicative.toAdd.injective.countable
  refine ⟨hc, this, fiveSum_pow, f 0, golden_sharp (fiveSum_pow (f 0)) ?_⟩
  change Finsupp.single (0 : ℕ) (1 : ZMod 5) ≠ 0
  exact Finsupp.single_ne_zero.mpr (by decide)

end Burnside
