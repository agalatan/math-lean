-- group-betti/GroupBetti/VWeak.lean
import GroupBetti.VBase

/-! # Closing a Fourier subspace under bounded coordinatewise limits
The two limiting processes are separate. First fix a finite support test
and pass along the sequence. Then approximate an orthogonal test vector
in ℓ². No enumeration of the group is needed.
-/
namespace GroupBetti.MW.VN
open Filter Finset
open scoped ENNReal lp Classical Topology
noncomputable section

variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
variable {G : Type*}

theorem energy (a : V G) : Fourier.Energy a (‖a‖^2) := by
  have hh : HasSum (fun x => ‖a x‖^2) (‖a‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) a
  exact fun E => (hh.summable.sum_le_tsum E (fun x _ => sq_nonneg _)).trans_eq hh.tsum_eq

theorem bessel {a : V G} (h : ‖a‖ ≤ 1) : Fourier.Bessel a :=
  fun E => (energy a E).trans (pow_le_one₀ (norm_nonneg _) h)


theorem e_norm (g : G) : ‖e g‖ = 1 := by
  rw [e,lp.norm_single (by norm_num),norm_one]

theorem mem_of_support {W : Submodule ℂ (V G)} (hc : IsClosed (W : Set (V G)))
    {v : V G} (h : ∀ g, v g ≠ 0 → e g ∈ W) : v ∈ W := by
  let T (E : Finset G) := ∑ x ∈ E, lp.single (E := fun _ => ℂ) 2 x (v x)
  have ht : Tendsto T atTop (𝓝 v) := lp.hasSum_single ENNReal.ofNat_ne_top v
  refine hc.mem_of_tendsto ht (Eventually.of_forall fun E => W.sum_mem ?_)
  intro x _
  by_cases hx : v x = 0
  · simp [hx]
  have hv := W.smul_mem (v x) (h x hx)
  simpa only [e,← lp.single_smul,smul_eq_mul,mul_one] using hv

/-- Identify the coefficient sum with an inner product after reindexing
by conjugation. This formulation works for any implementation of the
right and conjugation actions with the specified coordinates. -/
theorem product_inner [Group G] (a b : V G) (u x : G) {v w : V G}
    (hv : ∀ h, v h = b (h*x⁻¹)) (hw : ∀ h, w h = a (u⁻¹*h*u)) :
    Fourier.product a b u x = inner ℂ v w := by
  rw [lp.inner_eq_tsum, ← (MulAut.conj u).toEquiv.tsum_eq]
  unfold Fourier.product
  apply tsum_congr
  intro h
  change star (b (u*h*u⁻¹*x⁻¹)) * a h = inner ℂ (v (u*h*u⁻¹)) (w (u*h*u⁻¹))
  rw [hv,hw,show u⁻¹ * (u*h*u⁻¹) * u = h by group,RCLike.inner_apply,mul_comm]
  rfl

theorem mem_of_coordinates {W : Submodule ℂ (V G)} (hc : IsClosed (W : Set (V G)))
    {v : ι → V G} {a : V G} {C : ℝ} (hm : ∀ n, v n ∈ W) (hb : ∀ n, ‖v n‖ ≤ C)
    (ht : ∀ x, Tendsto (fun n => v n x) atTop (𝓝 (a x))) : a ∈ W := by
  have he : Wᗮᗮ = W := by
    rw [Submodule.orthogonal_orthogonal_eq_closure]
    exact SetLike.coe_injective hc.closure_eq
  rw [← he, Submodule.mem_orthogonal]
  intro u hu
  let T (E : Finset G) := ∑ x ∈ E, lp.single (E := fun _ => ℂ) 2 x (u x)
  have ht' : Tendsto T atTop (𝓝 u) := lp.hasSum_single ENNReal.ofNat_ne_top u
  have hlim (E : Finset G) : Tendsto (fun n => inner ℂ (T E) (v n)) atTop
      (𝓝 (inner ℂ (T E) a)) := by
    simp only [T,sum_inner,lp.inner_single_left]
    exact tendsto_finsetSum E fun x _ => tendsto_const_nhds.inner (ht x)
  have hbound (E : Finset G) : ‖inner ℂ (T E) a‖ ≤ ‖T E - u‖ * C := by
    refine le_of_tendsto (hlim E).norm (Eventually.of_forall fun n => ?_)
    have hz : inner ℂ u (v n) = 0 := (W.mem_orthogonal' _).mp hu _ (hm n)
    have h := (norm_inner_le_norm (𝕜 := ℂ) (T E - u) (v n)).trans
      (mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _))
    simpa only [inner_sub_left,hz,sub_zero] using h
  have h := le_of_tendsto_of_tendsto'
    (ht'.inner (𝕜 := ℂ) (tendsto_const_nhds (x := a))).norm
    ((ht'.sub (tendsto_const_nhds (x := u))).norm.mul_const C) hbound
  simpa using h

end
end GroupBetti.MW.VN
