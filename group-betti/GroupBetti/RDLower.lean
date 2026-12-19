-- group-betti/GroupBetti/RDLower.lean
import GroupBetti.RDBase

/-! # Lower semicontinuity of reduced norms from finite injectivity

Below the reduced norm there is a single finitely supported test vector.
Injectivity on its support and on the translated support preserves both
norms exactly, including all collisions between products in the source.
-/
noncomputable section
namespace GroupBetti.MW.RD
open MW.VN Finset Filter
open scoped ENNReal lp Classical Topology InnerProductSpace

variable {D G I : Type*} [Group D] [Group G]


omit [Group G] [Group D] in
theorem norm_sum_basis (p : D → G) (T : Finset I) (f : I → ℂ) (z : I → D)
    (hi : Set.InjOn p (T.image z : Set D)) :
    ‖∑ i ∈ T, f i • e (p (z i))‖ = ‖∑ i ∈ T, f i • e (z i)‖ := by
  let v : V G := ∑ i ∈ T, f i • e (p (z i))
  let w : V D := ∑ i ∈ T, f i • e (z i)
  have he : inner ℂ v v = inner ℂ w w := by
    unfold v w
    rw [sum_inner, sum_inner]
    refine sum_congr rfl ?_
    intro i hi'
    rw [inner_sum, inner_sum]
    refine sum_congr rfl ?_
    intro j hj
    have hij : p (z i) = p (z j) ↔ z i = z j :=
      ⟨fun h => hi (mem_image_of_mem z hi') (mem_image_of_mem z hj) h, congrArg p⟩
    simp only [inner_smul_left, inner_smul_right, inner_e, e_apply, hij]
  have hn := congrArg (RCLike.re (K := ℂ)) he
  rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hn
  change ‖v‖ = ‖w‖
  nlinarith [norm_nonneg v, norm_nonneg w]

omit [Group D] in
/-- Every strict lower bound on the operator norm is witnessed on a
finitely supported vector. -/
theorem finite_test (a : Op D) {r : ℝ} (hr : 0 ≤ r) (ha : r < ‖a‖) :
    ∃ (B : Finset D) (c : D → ℂ),
      r * ‖∑ x ∈ B, c x • e x‖ < ‖a (∑ x ∈ B, c x • e x)‖ := by
  by_contra! h
  apply ha.not_ge
  apply ContinuousLinearMap.opNorm_le_bound a hr
  intro v
  let W := fun B : Finset D => ∑ x ∈ B, v x • e x
  have hw : Tendsto W atTop (𝓝 v) := by
    have ht : Tendsto (fun B : Finset D => ∑ x ∈ B, lp.single (E := fun _ => ℂ) 2 x (v x))
        atTop (𝓝 v) := lp.hasSum_single ENNReal.ofNat_ne_top v
    simpa only [W, e, ← lp.single_smul, smul_eq_mul, mul_one] using ht
  exact le_of_tendsto_of_tendsto ((a.continuous.tendsto _).comp hw).norm (hw.norm.const_mul r)
    (Eventually.of_forall fun B => h B v)

private theorem eval_test (φ : D →* G) (T B : Finset D) (f c : D → ℂ) :
    eval φ T f (∑ x ∈ B, c x • e (φ x)) =
      ∑ z ∈ T ×ˢ B, (f z.1 * c z.2) • e (φ (z.1*z.2)) := by
  rw [eval, _root_.sum_apply, sum_product]
  apply sum_congr rfl
  intro t _
  simp only [_root_.smul_apply, map_sum, map_smul, lhs_e, smul_smul, map_mul, mul_comm]

/-- A single finite set works for every homomorphism, irrespective of
the target group. -/
theorem finite_certificate (T : Finset D) (f : D → ℂ) {r : ℝ}
    (hr : r < ‖eval (MonoidHom.id D) T f‖) :
    ∃ U : Finset D, ∀ (φ : D →* G), Set.InjOn φ (U : Set D) → r < ‖eval φ T f‖ := by
  by_cases hn : r < 0
  · exact ⟨∅, fun φ _ => hn.trans_le (norm_nonneg _)⟩
  obtain ⟨B, c, ht⟩ := finite_test _ (le_of_not_gt hn) hr
  let z := fun u : D × D => u.1*u.2
  refine ⟨B ∪ (T ×ˢ B).image z, ?_⟩
  intro φ hi
  let v : V G := ∑ x ∈ B, c x • e (φ x)
  have he : ‖v‖ = ‖∑ x ∈ B, c x • e x‖ := by
    refine norm_sum_basis φ B c id (hi.mono ?_)
    simp only [image_id]
    exact fun _ hx => mem_union_left _ hx
  have he' : ‖eval φ T f v‖ = ‖eval (MonoidHom.id D) T f (∑ x ∈ B, c x • e x)‖ := by
    unfold v
    have hid := eval_test (MonoidHom.id D) T B f c
    simp only [MonoidHom.id_apply] at hid
    rw [eval_test φ T B f c, hid]
    exact norm_sum_basis φ (T ×ˢ B) (fun u => f u.1 * c u.2) z
      (hi.mono (fun _ hx => mem_union_right _ hx))
  by_contra! h
  have h' := (eval φ T f).le_opNorm v
  rw [he'] at h'
  rw [he] at h'
  exact ht.not_ge (h'.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)))

theorem lower (φ : ℕ → D →* G)
    (hinj : ∀ T : Finset D, ∀ᶠ n in atTop, Set.InjOn (φ n) (T : Set D))
    (T : Finset D) (f : D → ℂ) :
    ∀ r : ℝ, r < ‖eval (MonoidHom.id D) T f‖ → ∀ᶠ n in atTop, r < ‖eval (φ n) T f‖ := by
  intro r hr
  obtain ⟨U, hU⟩ := finite_certificate (G := G) T f hr
  exact (hinj U).mono fun n hn => hU (φ n) hn

end GroupBetti.MW.RD
