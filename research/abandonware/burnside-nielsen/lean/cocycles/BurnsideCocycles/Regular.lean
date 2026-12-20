-- BurnsideCocycles/Regular.lean
import BurnsideCocycles.Base
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
The left regular representation, allowing arbitrary multiplicity.
The action is on a concrete space of square-summable functions, even for
uncountable groups. Coefficients vanish at infinity by truncation.
-/

noncomputable section
namespace Burnside
open Filter
open scoped ENNReal lp RealInnerProductSpace Topology

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem posTwo : 0 < (2 : ℝ≥0∞).toReal := by
  rw [ENNReal.toReal_ofNat]
  positivity

private def shift (g : G) (v : ℓ²(G, E)) : ℓ²(G, E) :=
  ⟨fun i => v (g⁻¹ * i), by
    refine (memℓp_gen_iff posTwo).mpr ?_
    exact ((Equiv.mulLeft g⁻¹).summable_iff).mpr ((lp.memℓp v).summable posTwo)⟩

omit [InnerProductSpace ℝ E] in
private theorem shift_apply (g : G) (v : ℓ²(G,E)) (i : G) :
    shift g v i = v (g⁻¹ * i) := rfl

private def shiftIso (g : G) : ℓ²(G,E) ≃ₗᵢ[ℝ] ℓ²(G,E) where
  toFun := shift g
  invFun := shift g⁻¹
  left_inv v := by
    apply lp.ext
    funext i
    simp [shift_apply]
  right_inv v := by
    apply lp.ext
    funext i
    simp [shift_apply]
  map_add' v w := by
    apply lp.ext
    funext i
    rfl
  map_smul' c v := by
    apply lp.ext
    funext i
    rfl
  norm_map' v := by
    rw [lp.norm_eq_tsum_rpow posTwo, lp.norm_eq_tsum_rpow posTwo v]
    congr 1
    exact (Equiv.mulLeft g⁻¹).tsum_eq (fun i => ‖v i‖ ^ (2 : ℝ≥0∞).toReal)

/-- Left translation, with values in any real inner product space. -/
def leftRegular (G E : Type*) [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Rep G ℓ²(G,E) where
  toFun := shiftIso
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro v
    apply lp.ext
    funext i
    change shift (1 : G) v i = v i
    simp [shift_apply]
  map_mul' g h := by
    apply LinearIsometryEquiv.ext
    intro v
    apply lp.ext
    funext i
    change shift (g*h) v i = shift g (shift h v) i
    simp [shift_apply, mul_assoc]

@[simp] theorem leftRegular_apply (g : G) (v : ℓ²(G,E)) (i : G) :
    leftRegular G E g v i = v (g⁻¹ * i) := rfl

omit [Group G] [InnerProductSpace ℝ E] in
private theorem entries_zero (v : ℓ²(G,E)) : Tendsto (fun i => v i) cofinite (𝓝 0) := by
  classical
  have ht := (lp.hasSum_single ENNReal.ofNat_ne_top v).summable.tendsto_cofinite_zero
  rw [tendsto_zero_iff_norm_tendsto_zero] at ht ⊢
  simpa only [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)] using ht

private theorem trunc_zero (v w : ℓ²(G,E)) (s : Finset G) [DecidableEq G] :
    Tendsto (fun g : G => ⟪leftRegular G E g v, ∑ i ∈ s, lp.single 2 i (w i)⟫)
      cofinite (𝓝 0) := by
  simp_rw [inner_sum, lp.inner_single_right, leftRegular_apply]
  have hi (i : G) : Tendsto (fun g : G => ⟪v (g⁻¹ * i), w i⟫) cofinite (𝓝 0) := by
    have hinj : Function.Injective (fun g : G => g⁻¹ * i) := by
      intro g h he
      exact inv_injective (mul_right_cancel he)
    have h := (entries_zero v).comp hinj.tendsto_cofinite
    simpa only [Function.comp_def, inner_zero_left] using
      h.inner (𝕜 := ℝ) (tendsto_const_nhds (x := w i))
  simpa using tendsto_finsetSum (a := fun _ => (0 : ℝ)) s (fun i _ => hi i)

/-- All coefficients of the regular representation vanish at infinity. -/
theorem leftRegular_mixing (G E : Type*) [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Mixing (leftRegular G E) := by
  classical
  intro v w
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hh := half_pos hε
  have hlim := lp.hasSum_single ENNReal.ofNat_ne_top w
  have hs : Tendsto (fun s : Finset G => ‖v‖ * ‖w - ∑ i ∈ s, lp.single 2 i (w i)‖)
      atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := w)).sub hlim).norm.const_mul ‖v‖
  obtain ⟨s, hs⟩ := (hs.eventually (gt_mem_nhds hh)).exists
  filter_upwards [Metric.tendsto_nhds.mp (trunc_zero v w s) _ hh] with g hg
  rw [dist_zero_right] at hg ⊢
  let z : ℓ²(G,E) := ∑ i ∈ s, lp.single 2 i (w i)
  have he : ‖⟪leftRegular G E g v, w-z⟫‖ < ε / 2 :=
    lt_of_le_of_lt (norm_inner_le_norm _ _) (by rwa [LinearIsometryEquiv.norm_map])
  rw [inner_sub_right] at he
  exact lt_of_le_of_lt (norm_le_norm_sub_add _ _) ((add_lt_add he hg).trans_eq (add_halves ε))

/-- The real left regular representation. -/
abbrev regular (G : Type*) [Group G] : Rep G ℓ²(G,ℝ) := leftRegular G ℝ

theorem regular_apply (g : G) (v : ℓ²(G,ℝ)) (i : G) :
    regular G g v i = v (g⁻¹ * i) := rfl

theorem regular_mixing (G : Type*) [Group G] : Mixing (regular G) :=
  leftRegular_mixing G ℝ
end Burnside

