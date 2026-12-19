-- group-betti/GroupBetti/MovingLower.lean
import GroupBetti.RDLower

/-! # Lower semicontinuity under convergence of moving matrix entries

A finite input witnesses a strict lower bound on the limiting operator norm.
A finite set of output coordinates still witnesses it. The two sets may be
transported separately, since only their respective norms enter the estimate.
-/
namespace GroupBetti.MW.VN
open Finset Filter
open scoped ENNReal lp Classical Topology

private theorem square_sum {D : Type*} (v : V D) :
    HasSum (fun x => ‖v x‖ ^ 2) (‖v‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) v

variable {G D : Type*} [Group G] [Group D]
    (φ : ℕ → D →* G)
    (hinj : ∀ T : Finset D, ∀ᶠ n in atTop, Set.InjOn (φ n) (T : Set D))

include hinj

private theorem moving_vector (u : ℕ → V G) (v : V D)
    (hc : ∀ x : D, Tendsto (fun n => u n (φ n x)) atTop (𝓝 (v x)))
    (r : ℝ) (hr : 0 ≤ r) (hv : r < ‖v‖) : ∀ᶠ n in atTop, r < ‖u n‖ := by
  have hs := (sq_lt_sq₀ hr (norm_nonneg _)).mpr hv
  obtain ⟨T, hT⟩ := ((square_sum v).eventually (lt_mem_nhds hs)).exists
  have ht : Tendsto (fun n => ∑ x ∈ T, ‖u n (φ n x)‖ ^ 2) atTop
      (𝓝 (∑ x ∈ T, ‖v x‖ ^ 2)) := tendsto_finsetSum T fun x _ => (hc x).norm.pow 2
  filter_upwards [hinj T, ht.eventually (lt_mem_nhds hT)] with n hi hn
  apply (sq_lt_sq₀ hr (norm_nonneg _)).mp
  refine hn.trans_le ?_
  rw [← sum_image (f := fun y => ‖u n y‖ ^ 2) hi]
  have hu := square_sum (u n)
  exact (hu.summable.sum_le_tsum _ (fun x _ => sq_nonneg _)).trans_eq hu.tsum_eq

/-- Eventual injectivity on finite sets and convergence of all corresponding
matrix entries suffice for the lower bound. No uniform norm bound is needed. -/
theorem moving_lower (A : ℕ → Op G) (B : Op D)
    (hc : ∀ x y : D, Tendsto (fun n => A n (e (φ n y)) (φ n x)) atTop (𝓝 (B (e y) x)))
    (r : ℝ) (hr : r < ‖B‖) : ∀ᶠ n in atTop, r < ‖A n‖ := by
  by_cases hn : r < 0
  · exact Eventually.of_forall fun _ => hn.trans_le (norm_nonneg _)
  have hr₀ := le_of_not_gt hn
  obtain ⟨T, c, ht⟩ := RD.finite_test B hr₀ hr
  let v : V D := ∑ y ∈ T, c y • e y
  let u : ℕ → V G := fun n => ∑ y ∈ T, c y • e (φ n y)
  have hv (x : D) : Tendsto (fun n => A n (u n) (φ n x)) atTop (𝓝 (B v x)) := by
    simp only [u, v, map_sum, map_smul, lp.coeFn_sum, lp.coeFn_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact tendsto_finsetSum T fun y _ => (hc x y).const_mul (c y)
  have hl := moving_vector φ hinj (fun n => A n (u n)) (B v) hv (r * ‖v‖)
    (mul_nonneg hr₀ (norm_nonneg _)) ht
  filter_upwards [hinj T, hl] with n hi h
  have he : ‖u n‖ = ‖v‖ := RD.norm_sum_basis (φ n) T c id (by simpa only [image_id])
  by_contra! hle
  have hb := (A n).le_opNorm (u n)
  rw [he] at hb
  exact h.not_ge (hb.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _)))

end GroupBetti.MW.VN
