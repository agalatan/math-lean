-- group-betti/GroupBetti/Burnside/Golden.lean
import GroupBetti.Statement.Hilbert

/-! # The radius at infinity and the sharp order-five bound -/

noncomputable section

/-! ## The norm at infinity of an inner cocycle with mixing linear part -/
namespace GroupBetti.Burnside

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

end GroupBetti.Burnside

/-! ## Exact order-five energy comparisons, by real squares

For an orbit of a vector or an affine point under an isometry of order five,
there are only two squared edge lengths. Completing a square using three
consecutive edges gives the golden-ratio estimates, without spectral theory.
-/

namespace GroupBetti.Burnside
open scoped RealInnerProductSpace
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {π : Rep G E} {b : G → E} {g : G}

private lemma three_edges (x y z : E) (D F : ℝ)
    (hx : ‖x‖ ^ 2 = D) (hy : ‖y‖ ^ 2 = D) (hz : ‖z‖ ^ 2 = D)
    (hxy : ‖x + y‖ ^ 2 = F) (hyz : ‖y + z‖ ^ 2 = F)
    (hxyz : ‖x + y + z‖ ^ 2 = F) (a : ℝ) :
    0 ≤ (1 + 2 * a) * F + (a ^ 2 - 2 * a) * D := by
  have he : ⟪x + y + z, y⟫ = F - D := by
    rw [inner_add_left, inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm y z]
    rw [norm_add_sq_real] at hxy hyz
    linarith
  have hs := sq_nonneg ‖x + y + z + a • y‖
  rw [norm_add_sq_real, hxyz, real_inner_smul_right, he, norm_smul, mul_pow, hy,
    Real.norm_eq_abs, sq_abs] at hs
  linarith

/-- Energy comparison between a displacement and the displacement by its square. -/
theorem golden_energy (hb : Cocycle π b) (hg : g ^ 5 = 1) :
    (3 - Real.sqrt 5) / 2 * ‖b g‖ ^ 2 ≤ ‖b (g ^ 2)‖ ^ 2 ∧
    ‖b (g ^ 2)‖ ^ 2 ≤ (3 + Real.sqrt 5) / 2 * ‖b g‖ ^ 2 := by
  let x := b g
  let y := π g x
  let z := π g y
  have he : x + y = b (g ^ 2) := by rw [pow_two, hb]
  have hf : y + z = π g (b (g ^ 2)) := by rw [← he, map_add]
  have ht : x + y + z = b (g ^ 3) := by
    rw [he, pow_succ g 2, hb, pow_two, map_mul]
    rfl
  have h1 : b 1 = 0 := by
    have hu := hb 1 1
    simp at hu
    exact hu
  have h3 : b (g ^ 3) = -π (g ^ 3) (b (g ^ 2)) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← hb, ← pow_add, hg, h1]
  have h := three_edges x y z (‖x‖ ^ 2) (‖b (g ^ 2)‖ ^ 2) rfl
    (by simp [y]) (by simp [z, y]) (by rw [he]) (by rw [hf, LinearIsometryEquiv.norm_map])
    (by rw [ht, h3, norm_neg, LinearIsometryEquiv.norm_map])
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 5 := by positivity
  change (3 - Real.sqrt 5) / 2 * ‖x‖ ^ 2 ≤ ‖b (g ^ 2)‖ ^ 2 ∧
    ‖b (g ^ 2)‖ ^ 2 ≤ (3 + Real.sqrt 5) / 2 * ‖x‖ ^ 2
  constructor
  · apply (mul_le_mul_iff_right₀ hp).mp
    linarith [h ((-1 + Real.sqrt 5) / 2), congrArg (· * ‖x‖ ^ 2) hs]
  · apply (mul_le_mul_iff_right₀ hp).mp
    linarith [h ((-1 - Real.sqrt 5) / 2), congrArg (· * ‖x‖ ^ 2) hs]

private lemma three_vertices (x y z : E) (D F : ℝ)
    (hy : ‖y‖ = ‖x‖) (hz : ‖z‖ = ‖x‖)
    (hxy : ‖x - y‖ ^ 2 = D) (hyz : ‖y - z‖ ^ 2 = D)
    (hxz : ‖x - z‖ ^ 2 = F) (a : ℝ) :
    2 * a * D + F ≤ (2 + a) ^ 2 * ‖x‖ ^ 2 := by
  have he : ⟪x + z, y⟫ = 2 * ‖x‖ ^ 2 - D := by
    rw [inner_add_left, real_inner_comm y z]
    rw [norm_sub_sq_real, hy] at hxy
    rw [norm_sub_sq_real, hy, hz] at hyz
    linarith
  have hs := sq_nonneg ‖x + z + a • y‖
  rw [norm_add_sq_real, norm_add_sq_real, real_inner_smul_right, he, norm_smul, mul_pow, hy,
    Real.norm_eq_abs, sq_abs, hz] at hs
  rw [norm_sub_sq_real, hz] at hxz
  linarith

/-- Optimal upper bound for a single order-five isometry in terms of its center. -/
theorem golden_point (π : Rep G E) (v : E) (hg : g ^ 5 = 1) :
    ‖v - π g v‖ ^ 2 ≤ (5 + Real.sqrt 5) / 2 * ‖v‖ ^ 2 := by
  let c := fun s : G => v - π s v
  have hc : Cocycle π c := by
    intro s t
    dsimp [c]
    rw [map_mul, map_sub]
    change v - π s (π t v) = _
    abel
  have h := (golden_energy hc hg).1
  dsimp only [c] at h
  have he : ‖π g v - π (g ^ 2) v‖ = ‖v - π g v‖ := by
    rw [pow_two, map_mul]
    change ‖π g v - π g (π g v)‖ = _
    rw [← map_sub, LinearIsometryEquiv.norm_map]
  have htri := three_vertices v (π g v) (π (g ^ 2) v) (‖v - π g v‖ ^ 2)
    (‖v - π (g ^ 2) v‖ ^ 2) (by simp) (by simp) rfl (by rw [he]) rfl
    ((1 + Real.sqrt 5) / 2)
  have hp : 0 < (5 + Real.sqrt 5) / 2 := by positivity
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith

/-- The order-five uniform estimate for a mixing coboundary with an infinite sublevel set. -/
theorem golden_uniform (hm : Mixing π) (hi : IsInner π b)
    {C : ℝ} (hC : {g | ‖b g‖ ≤ C}.Infinite) (hg : g ^ 5 = 1) :
    4 * ‖b g‖ ^ 2 ≤ (5 + Real.sqrt 5) * C ^ 2 := by
  obtain ⟨v, hv⟩ := hi
  have hr := inner_radius hm hv hC
  have hs := pow_le_pow_left₀ (by positivity) hr 2
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at hs
  rw [hv]
  linarith [golden_point π v hg, mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ 5 + Real.sqrt 5)]

end GroupBetti.Burnside

end
