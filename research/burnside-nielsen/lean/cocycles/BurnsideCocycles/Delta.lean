-- BurnsideCocycles/Delta.lean
import BurnsideCocycles.Regular
import BurnsideCocycles.Moment

/-! # Point masses separate vectors in a multiple of the regular representation. -/

namespace Burnside
open scoped ENNReal lp RealInnerProductSpace
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every diagonal coefficient associated with a point mass is supported at one. -/
theorem delta_coefficient [DecidableEq G] (i : G) (v : E) {g : G} (hg : g ≠ 1) :
    ⟪leftRegular G E g (lp.single 2 i v), lp.single 2 i v⟫ = 0 := by
  have hn : g⁻¹ * i ≠ i := fun hi =>
    hg (inv_eq_one.mp (mul_right_cancel (hi.trans (one_mul i).symm)))
  rw [lp.inner_single_right, leftRegular_apply, lp.single_apply_ne _ _ _ hn, inner_zero_left]

theorem delta_summable [DecidableEq G] (i : G) (v : E) :
    Summable (fun g : G => |⟪leftRegular G E g (lp.single 2 i v), lp.single 2 i v⟫|) := by
  apply summable_of_ne_finset_zero (s := {1})
  intro g hg
  rw [delta_coefficient i v (by simpa using hg), abs_zero]

omit [Group G] in
/-- A vector orthogonal to all point masses must vanish. -/
theorem delta_separates [DecidableEq G] {w : ℓ²(G,E)}
    (hw : ∀ (i : G) (v : E), ⟪w, lp.single 2 i v⟫ = 0) : w = 0 := by
  apply lp.ext
  funext i
  have he := hw i (w i)
  rw [lp.inner_single_right, inner_self_eq_zero] at he
  exact he

/-- Finite-moment tests suffice in every multiplicity of the regular representation. -/
theorem regular_total (G E : Type*) [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ∀ w : ℓ²(G,E), (∀ ξ, FiniteMoment (leftRegular G E) ξ → ⟪w, ξ⟫ = 0) → w = 0 := by
  classical
  intro w hw
  refine delta_separates fun i v => hw (lp.single 2 i v) ⟨0, ?_⟩
  simpa using delta_summable i v

end Burnside
