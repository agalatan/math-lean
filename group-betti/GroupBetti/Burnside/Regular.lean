-- group-betti/GroupBetti/Burnside/Regular.lean
import GroupBetti.Statement.Hilbert

/-! # Mixing, point masses and atom bounds for regular coefficients -/

noncomputable section

/-!
The left regular representation, allowing arbitrary multiplicity.
The action is on a concrete space of square-summable functions, even for
uncountable groups. Coefficients vanish at infinity by truncation.
-/

namespace GroupBetti.Burnside
open Filter
open scoped ENNReal lp RealInnerProductSpace Topology

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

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

theorem regular_apply (g : G) (v : ℓ²(G,ℝ)) (i : G) :
    regular G g v i = v (g⁻¹ * i) := rfl

theorem regular_mixing (G : Type*) [Group G] : Mixing (regular G) :=
  leftRegular_mixing G ℝ
end GroupBetti.Burnside

/-! ## A norm estimate from the largest mass of a fiber -/

namespace GroupBetti.Burnside
open scoped ENNReal lp RealInnerProductSpace
variable {G E : Type*} [Group G] [DecidableEq G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma shift_single (g x : G) (v : E) :
    leftRegular G E g (lp.single 2 x v) = lp.single 2 (g * x) v := by
  apply lp.ext
  funext i
  rw [leftRegular_apply]
  by_cases hi : i = g * x
  · rw [hi, inv_mul_cancel_left, lp.single_apply_self, lp.single_apply_self]
  · have hn : g⁻¹ * i ≠ x := fun t => hi (inv_mul_eq_iff_eq_mul.mp t)
    rw [lp.single_apply_ne _ _ _ hn, lp.single_apply_ne _ _ _ hi]

/-- A subprobability average of translates of a point mass has norm controlled
by the square root of the largest fiber mass. -/
theorem atom_bound {A : Finset G} {p : G → ℝ} (f : G → G) (D : G → Prop) [DecidablePred D]
    {R : ℝ} (hR : 0 ≤ R) (hp : ∀ u ∈ A, 0 ≤ p u) (hm : ∑ u ∈ A, p u = 1)
    (hf : ∀ t, (∑ u ∈ A, if D u ∧ f u = t then p u else 0) ≤ R ^ 2)
    (x : G) (v : E) :
    ‖∑ u ∈ A, p u • (if D u then leftRegular G E (f u) (lp.single 2 x v) else 0)‖ ≤ R * ‖v‖ := by
  let w := fun u => if D u then leftRegular G E (f u) (lp.single 2 x v) else 0
  let y := ∑ u ∈ A, p u • w u
  have hat (t : G) : ⟪y, lp.single 2 (t * x) v⟫ ≤ R ^ 2 * ‖v‖ ^ 2 := by
    calc
      _ = (∑ u ∈ A, if D u ∧ f u = t then p u else 0) * ‖v‖ ^ 2 := by
        unfold y
        rw [sum_inner, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro u _
        rw [real_inner_smul_left]
        by_cases hd : D u
        · simp only [w, hd, ite_true, shift_single, lp.inner_single_right, true_and]
          by_cases h : f u = t
          · rw [h, lp.single_apply_self, real_inner_self_eq_norm_sq, ite_eq_left rfl]
          · have hn : t * x ≠ f u * x := fun h' => h (mul_right_cancel h'.symm)
            rw [lp.single_apply_ne _ _ _ hn, inner_zero_left, ite_eq_right h, mul_zero, zero_mul]
        · simp [w, hd]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hf t) (sq_nonneg _)
  have hy (u : G) : ⟪y, w u⟫ ≤ R ^ 2 * ‖v‖ ^ 2 := by
    unfold w
    split
    · rw [shift_single]
      exact hat (f u)
    · rw [inner_zero_right]
      positivity
  change ‖y‖ ≤ R * ‖v‖
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, ← real_inner_self_eq_norm_sq]
  calc
    _ = ∑ u ∈ A, p u * ⟪y, w u⟫ := by
      conv_lhs => rhs; unfold y
      simp only [inner_sum, real_inner_smul_right]
    _ ≤ ∑ u ∈ A, p u * (R ^ 2 * ‖v‖ ^ 2) :=
      Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hy u) (hp u hu)
    _ = _ := by rw [← Finset.sum_mul, hm, one_mul]

end GroupBetti.Burnside

/-! ## Point masses separate vectors in a multiple of the regular representation. -/

namespace GroupBetti.Burnside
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

end GroupBetti.Burnside

end
