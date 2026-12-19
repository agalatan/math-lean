-- group-betti/GroupBetti/Burnside/Heat.lean
import GroupBetti.Burnside.Walk

/-! # Vertex expansion and heat kernel decay -/

noncomputable section

namespace GroupBetti.Burnside
open scoped Pointwise
open Finset
variable {G : Type*} [Group G] [DecidableEq G] {S : Finset G}

/-- Lift vertex expansion to a bound comparing nonnegative functions by
subtracting the smallest value on the source until it is exhausted. -/
theorem layer_bound {c : ℝ} (he : ∀ A : Finset G,
    c * (A.card : ℝ) ≤ ((S * A).card : ℝ)) (A : Finset G) (f g : G → ℝ)
    (hf : ∀ x ∈ A, 0 ≤ f x) (hfg : ∀ s ∈ S, ∀ x ∈ A, f x ≤ g (s * x)) :
    c * (∑ x ∈ A, f x) ≤ ∑ y ∈ S * A, g y := by
  induction A using Finset.strongInductionOn generalizing f g with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with hempty|ha
    · simp [hempty]
    obtain ⟨x, hx, hmin⟩ := A.exists_min_image f ha
    have hh := ih (A.erase x) (erase_ssubset hx)
      (fun z => f z - f x) (fun z => g z - f x)
      (fun z hz => sub_nonneg.mpr (hmin z (mem_of_mem_erase hz)))
      (fun s hs z hz => sub_le_sub_right (hfg s hs z (mem_of_mem_erase hz)) _)
    have hg : ∀ z ∈ S * A, 0 ≤ g z - f x := by
      intro z hz
      obtain ⟨s, hs, y, hy, rfl⟩ := Finset.mem_mul.mp hz
      exact sub_nonneg.mpr ((hmin y hy).trans (hfg s hs y hy))
    have hh' := hh.trans (sum_le_sum_of_subset_of_nonneg
      (Finset.mul_subset_mul_left (erase_subset x A)) (fun z hz _ => hg z hz))
    rw [sum_erase_eq_sub hx, sub_self, sub_zero, sum_sub_distrib,
      sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at hh'
    have hvol := mul_le_mul_of_nonneg_right (he A) (hf x hx)
    linarith

omit [DecidableEq G] in
/-- The pointwise, scalar version of the variance bound. -/
private theorem variance_upper {δ : ℝ} (hd : 0 < δ)
    (f : G → ℝ) {s : G} (hs : s ∈ S) (x : G) :
    δ * (f x)^2 ≤ (δ + δ^2) * (averageStep S f (s * x))^2 +
      (1+δ) * ∑ r ∈ S, (f (r⁻¹ * (s * x)) - averageStep S f (s * x))^2 := by
  let m := averageStep S f (s * x)
  have he : (f x - m)^2 ≤ ∑ r ∈ S, (f (r⁻¹ * (s * x)) - m)^2 := by
    simpa only [inv_mul_cancel_left] using
      (single_le_sum (f := fun r => (f (r⁻¹ * (s * x)) - m)^2)
        (fun _ _ => sq_nonneg _) hs)
  have he' := mul_le_mul_of_nonneg_left he (show 0 ≤ 1 + δ by linarith)
  change δ * (f x)^2 ≤ (δ + δ^2) * m^2 +
      (1+δ) * ∑ r ∈ S, (f (r⁻¹ * (s * x)) - m)^2
  linarith [sq_nonneg (f x - (1+δ) * m)]

omit [DecidableEq G] in
/-- Expand the square around the mean. -/
private theorem variance (hs : S.Nonempty) (f : G → ℝ) (y : G) :
    ∑ r ∈ S, (f (r⁻¹ * y) - averageStep S f y)^2 =
      (∑ r ∈ S, (f (r⁻¹ * y))^2) - (S.card : ℝ) * (averageStep S f y)^2 := by
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hs).ne'
  let m := averageStep S f y
  have hmean : (∑ r ∈ S, f (r⁻¹ * y)) = m * (S.card : ℝ) := by
    exact (div_mul_cancel₀ _ hc).symm
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, sum_const, nsmul_eq_mul, hmean]
  dsimp [m]
  ring

private theorem translate_sq_sum (f : G → ℝ) {A : Finset G}
    (hf : Function.support f ⊆ ↑A) {s : G} (hs : s ∈ S) :
    ∑ y ∈ S * A, (f (s⁻¹ * y))^2 = ∑ x ∈ A, (f x)^2 := by
  have hsub : A.image (fun x => s * x) ⊆ S * A := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mul_mem_mul hs hx
  rw [← sum_subset hsub, Finset.sum_image]
  · simp only [inv_mul_cancel_left]
  · exact (mul_right_injective s).injOn
  · intro y _ hny
    have hz : f (s⁻¹ * y) = 0 := by
      by_contra hn
      exact hny (Finset.mem_image.mpr ⟨s⁻¹ * y, hf hn, mul_inv_cancel_left s y⟩)
    simp [hz]

private theorem total_variance (hs : S.Nonempty) (f : G → ℝ) {A : Finset G}
    (hf : Function.support f ⊆ ↑A) :
    (∑ y ∈ S * A, ∑ r ∈ S, (f (r⁻¹ * y) - averageStep S f y)^2) =
      (S.card : ℝ) * ((∑ x ∈ A, (f x)^2) - ∑ y ∈ S * A, (averageStep S f y)^2) := by
  simp only [variance hs f, sum_sub_distrib, ← mul_sum]
  rw [sum_comm]
  have h : (∑ r ∈ S, ∑ y ∈ S * A, (f (r⁻¹ * y))^2) =
      ∑ _ ∈ S, ∑ x ∈ A, (f x)^2 := by
    exact sum_congr rfl fun _ hr => translate_sq_sum f hf hr
  rw [h, sum_const, nsmul_eq_mul, mul_sub]

theorem energy_step (hs : S.Nonempty) {δ : ℝ} (hd : 0 < δ)
    (he : ∀ A : Finset G, (1+2*δ) * (A.card : ℝ) ≤ ((S * A).card : ℝ))
    (f : G → ℝ) {A : Finset G} (hf : Function.support f ⊆ ↑A) :
    ∑ y ∈ S * A, (averageStep S f y)^2 ≤
      (1 - δ^2 / ((1+δ) * S.card)) * (∑ x ∈ A, (f x)^2) := by
  have hc : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hs
  have hv := total_variance hs f hf
  have hvp : 0 ≤ (∑ x ∈ A, (f x)^2) - ∑ y ∈ S * A, (averageStep S f y)^2 := by
    apply nonneg_of_mul_nonneg_right _ hc
    rw [← hv]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have bound := layer_bound he A (fun x => δ * (f x)^2)
    (fun y => (δ + δ^2) * (averageStep S f y)^2 +
      (1+δ) * ∑ r ∈ S, (f (r⁻¹ * y) - averageStep S f y)^2)
    (fun _ _ => mul_nonneg hd.le (sq_nonneg _))
    (fun _ h _ _ => variance_upper hd f h _)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, hv] at bound
  have hz := mul_nonneg (show 0 ≤ δ + δ^2 by positivity) hvp
  rw [sub_mul, one_mul, ← mul_div_right_comm, le_sub_comm, div_le_iff₀ (by positivity)]
  linarith

/-- Exponential decay of the collision probability of the averageStep under
vertex expansion. No symmetry of the step set is needed. -/
theorem heat_decay (h1 : (1 : G) ∈ S) (he : Expands S) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ n : ℕ,
      (∑ᶠ y : G, (((averageStep S)^[n] deltaOne) y)^2) ≤ ρ^n := by
  obtain ⟨ε, hε, he⟩ := he
  let δ := ε / 2
  have hd : 0 < δ := by dsimp [δ]; positivity
  have he' : ∀ A : Finset G, (1+2*δ) * (A.card : ℝ) ≤ ((S * A).card : ℝ) := by
    rwa [show 1+2*δ = 1+ε by dsimp [δ]; ring]
  let ρ := max 0 (1 - δ^2 / ((1+δ) * (S.card : ℝ)))
  have hs : S.Nonempty := ⟨1, h1⟩
  have hc : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hs
  have hr : 0 ≤ ρ := le_max_left _ _
  have hr' : ρ < 1 := max_lt zero_lt_one (sub_lt_self 1 (by positivity))
  refine ⟨ρ, hr, hr', fun n => ?_⟩
  rw [finsum_eq_sum_of_support_subset (s := S^n)]
  · induction n with
    | zero =>
      simp [deltaOne]
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', pow_succ' ρ n]
      refine (energy_step hs hd he' _ (walk_support S n)).trans ?_
      exact mul_le_mul (le_max_right _ _) ih (Finset.sum_nonneg fun _ _ => sq_nonneg _) hr
  · intro y hy
    apply walk_support S n
    exact fun h => hy (by simp [h])

end GroupBetti.Burnside

end
