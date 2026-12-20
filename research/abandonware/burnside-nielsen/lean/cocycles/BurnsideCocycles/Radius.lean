-- BurnsideCocycles/Radius.lean
import BurnsideCocycles.Fixed

/-! # The norm at infinity of an inner cocycle with mixing linear part -/
namespace Burnside

open Filter
open scoped Topology RealInnerProductSpace
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {π : Rep G E} {b : G → E} {v : E}

/-- The exact norm at infinity is determined by the distance to the fixed point. -/
theorem inner_norm_tendsto (hm : Mixing π) (hv : ∀ g, b g = v - π g v) :
    Tendsto (fun g => ‖b g‖) cofinite (𝓝 (Real.sqrt 2 * ‖v‖)) := by
  have ht : Tendsto (fun g => ‖b g‖ ^ 2) cofinite (𝓝 (2 * ‖v‖ ^ 2)) := by
    have hc : Tendsto (fun _ : G => ‖v‖ ^ 2) cofinite (𝓝 (‖v‖ ^ 2)) := tendsto_const_nhds
    have hf := (hc.sub ((hm v v).const_mul 2)).add hc
    rw [show ‖v‖ ^ 2 - 2 * (0 : ℝ) + ‖v‖ ^ 2 = 2 * ‖v‖ ^ 2 by ring] at hf
    apply hf.congr'
    exact Eventually.of_forall fun g => by
      dsimp
      rw [hv, norm_sub_sq_real, real_inner_comm (π g v) v, LinearIsometryEquiv.norm_map]
  simpa only [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq (norm_nonneg _)]
    using ht.sqrt

/-- An affine isometric action with mixing linear part on an infinite group
has at most one fixed point. -/
theorem inner_unique [Infinite G] (hm : Mixing π) (hv : ∀ g, b g = v - π g v)
    {w : E} (hw : ∀ g, b g = w - π g w) : v = w := by
  have hd (g : G) : (0 : E) = (v - w) - π g (v - w) := by
    rw [map_sub]
    calc
      0 = (v - π g v) - (w - π g w) := by rw [← hv, ← hw, sub_self]
      _ = _ := by abel
  have ht := inner_norm_tendsto (b := fun _ => 0) hm hd
  exact sub_eq_zero.mp (by simpa using ht)

/-- If infinitely many displacements have norm at most C, a fixed point in
a mixing action lies within radius C divided by the square root of two. -/
theorem inner_radius (hm : Mixing π) (hv : ∀ g, b g = v - π g v)
    {C : ℝ} (hC : {g | ‖b g‖ ≤ C}.Infinite) : Real.sqrt 2 * ‖v‖ ≤ C := by
  by_contra! h
  have hf := eventually_cofinite.mp ((inner_norm_tendsto hm hv).eventually_const_lt h)
  exact hC (hf.subset fun g hg => not_lt_of_ge hg)

/-- The global displacement bound from just one infinite sublevel set. -/
theorem inner_uniform (hm : Mixing π) (hi : IsInner π b)
    {C : ℝ} (hC : {g | ‖b g‖ ≤ C}.Infinite) (g : G) :
    ‖b g‖ ≤ Real.sqrt 2 * C := by
  obtain ⟨v, hv⟩ := hi
  rw [hv]
  calc
    ‖v - π g v‖ ≤ ‖v‖ + ‖π g v‖ := norm_sub_le _ _
    _ = Real.sqrt 2 * (Real.sqrt 2 * ‖v‖) := by
      rw [LinearIsometryEquiv.norm_map, ← mul_assoc, Real.mul_self_sqrt (by norm_num), two_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (inner_radius hm hv hC) (Real.sqrt_nonneg _)

end Burnside
