-- group-betti/GroupBetti/Burnside/OrbitHeat.lean
import GroupBetti.Burnside.Conjugation

/-! # Heat kernel decay on conjugacy classes -/

noncomputable section

namespace GroupBetti.Burnside
open scoped Pointwise
open Finset
variable {G : Type*} [Group G] [DecidableEq G] {S : Finset G}

theorem mem_conjSet {A : Finset G} {y : G} :
    y ∈ conjSet S A ↔ ∃ s ∈ S, ∃ x ∈ A, s*x*s⁻¹ = y := by
  simp [conjSet]

theorem conjSet_mono {A B : Finset G} (h : A ⊆ B) : conjSet S A ⊆ conjSet S B := by
  intro y hy
  obtain ⟨s, hs, x, hx, rfl⟩ := mem_conjSet.mp hy
  exact mem_conjSet.mpr ⟨s, hs, x, h hx, rfl⟩

theorem conj_walk_support (S : Finset G) (h : G) (n : ℕ) :
    Function.support ((conjWalk S)^[n] (deltaAt h)) ⊆ ↑((conjSet S)^[n] {h}) := by
  induction n with
  | zero => simp [Function.support, deltaAt]
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    intro y hy
    by_contra hn
    have hz (s : G) (hs : s ∈ S) : ((conjWalk S)^[n] (deltaAt h)) (s⁻¹*y*s) = 0 := by
      by_contra h'
      exact hn (mem_conjSet.mpr ⟨s, hs, _, ih h', by simp [mul_assoc]⟩)
    exact hy (by rw [conjWalk, Finset.sum_eq_zero hz, zero_div])

variable {P : G → Prop}

private theorem iterate_mem (hinv : ∀ s ∈ S, ∀ h : G, P h → P (s*h*s⁻¹))
    {h : G} (hh : P h) (n : ℕ) : ∀ a ∈ (conjSet S)^[n] {h}, P a := by
  induction n with
  | zero => simpa using hh
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro y hy
    obtain ⟨s, hs, x, hx, rfl⟩ := mem_conjSet.mp hy
    exact hinv s hs x (ih x hx)

/-- Lift vertex expansion to a bound comparing nonnegative functions by
subtracting the smallest value on the source until it is exhausted. -/
theorem conj_layer_bound {c : ℝ} (he : ∀ A : Finset G, (∀ a ∈ A, P a) →
    c * (A.card : ℝ) ≤ ((conjSet S A).card : ℝ)) (A : Finset G) (hA : ∀ a ∈ A, P a) (f g : G → ℝ)
    (hf : ∀ x ∈ A, 0 ≤ f x) (hfg : ∀ s ∈ S, ∀ x ∈ A, f x ≤ g (s * x * s⁻¹)) :
    c * (∑ x ∈ A, f x) ≤ ∑ y ∈ conjSet S A, g y := by
  induction A using Finset.strongInductionOn generalizing f g with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with hempty|ha
    · have heq : conjSet S ∅ = ∅ := by ext y; simp [mem_conjSet]
      simp [hempty, heq]
    obtain ⟨x, hx, hmin⟩ := A.exists_min_image f ha
    have hh := ih (A.erase x) (erase_ssubset hx) (fun z hz => hA z (mem_of_mem_erase hz))
      (fun z => f z - f x) (fun z => g z - f x)
      (fun z hz => sub_nonneg.mpr (hmin z (mem_of_mem_erase hz)))
      (fun s hs z hz => sub_le_sub_right (hfg s hs z (mem_of_mem_erase hz)) _)
    have hg : ∀ z ∈ conjSet S A, 0 ≤ g z - f x := by
      intro z hz
      obtain ⟨s, hs, y, hy, rfl⟩ := mem_conjSet.mp hz
      exact sub_nonneg.mpr ((hmin y hy).trans (hfg s hs y hy))
    have hh' := hh.trans (sum_le_sum_of_subset_of_nonneg
      (conjSet_mono (erase_subset x A)) (fun z hz _ => hg z hz))
    rw [sum_erase_eq_sub hx, sub_self, sub_zero, sum_sub_distrib,
      sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at hh'
    have hvol := mul_le_mul_of_nonneg_right (he A hA) (hf x hx)
    linarith

omit [DecidableEq G] in
/-- The pointwise, scalar version of the conj_variance bound. -/
private theorem conj_variance_upper {δ : ℝ} (hd : 0 < δ)
    (f : G → ℝ) {s : G} (hs : s ∈ S) (x : G) :
    δ * (f x)^2 ≤ (δ + δ^2) * (conjWalk S f (s * x * s⁻¹))^2 +
      (1+δ) * ∑ r ∈ S, (f (r⁻¹ * (s * x * s⁻¹) * r) - conjWalk S f (s * x * s⁻¹))^2 := by
  let m := conjWalk S f (s * x * s⁻¹)
  have he : (f x - m)^2 ≤ ∑ r ∈ S, (f (r⁻¹ * (s * x * s⁻¹) * r) - m)^2 := by
    simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using
      (single_le_sum (f := fun r => (f (r⁻¹ * (s * x * s⁻¹) * r) - m)^2)
        (fun _ _ => sq_nonneg _) hs)
  have he' := mul_le_mul_of_nonneg_left he (show 0 ≤ 1 + δ by linarith)
  change δ * (f x)^2 ≤ (δ + δ^2) * m^2 +
      (1+δ) * ∑ r ∈ S, (f (r⁻¹ * (s * x * s⁻¹) * r) - m)^2
  linarith [sq_nonneg (f x - (1+δ) * m)]

omit [DecidableEq G] in
/-- Expand the square around the mean. -/
private theorem conj_variance (hs : S.Nonempty) (f : G → ℝ) (y : G) :
    ∑ r ∈ S, (f (r⁻¹ * y * r) - conjWalk S f y)^2 =
      (∑ r ∈ S, (f (r⁻¹ * y * r))^2) - (S.card : ℝ) * (conjWalk S f y)^2 := by
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hs).ne'
  let m := conjWalk S f y
  have hmean : (∑ r ∈ S, f (r⁻¹ * y * r)) = m * (S.card : ℝ) := by
    exact (div_mul_cancel₀ _ hc).symm
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, sum_const, nsmul_eq_mul, hmean]
  dsimp [m]
  ring

private theorem conj_translate_sq_sum (f : G → ℝ) {A : Finset G}
    (hf : Function.support f ⊆ ↑A) {s : G} (hs : s ∈ S) :
    ∑ y ∈ conjSet S A, (f (s⁻¹ * y * s))^2 = ∑ x ∈ A, (f x)^2 := by
  have hsub : A.image (fun x => s * x * s⁻¹) ⊆ conjSet S A := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact mem_conjSet.mpr ⟨s, hs, x, hx, rfl⟩
  rw [← sum_subset hsub, Finset.sum_image]
  · simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  · exact fun _ _ _ _ h => mul_left_cancel (mul_right_cancel h)
  · intro y _ hny
    have hz : f (s⁻¹ * y * s) = 0 := by
      by_contra hn
      exact hny (Finset.mem_image.mpr ⟨s⁻¹ * y * s, hf hn, by simp [mul_assoc]⟩)
    simp [hz]

private theorem conj_total_variance (hs : S.Nonempty) (f : G → ℝ) {A : Finset G}
    (hf : Function.support f ⊆ ↑A) :
    (∑ y ∈ conjSet S A, ∑ r ∈ S, (f (r⁻¹ * y * r) - conjWalk S f y)^2) =
      (S.card : ℝ) * ((∑ x ∈ A, (f x)^2) - ∑ y ∈ conjSet S A, (conjWalk S f y)^2) := by
  simp only [conj_variance hs f, sum_sub_distrib, ← mul_sum]
  rw [sum_comm]
  have h : (∑ r ∈ S, ∑ y ∈ conjSet S A, (f (r⁻¹ * y * r))^2) =
      ∑ _ ∈ S, ∑ x ∈ A, (f x)^2 := by
    exact sum_congr rfl fun _ hr => conj_translate_sq_sum f hf hr
  rw [h, sum_const, nsmul_eq_mul, mul_sub]

theorem conj_energy_step (hs : S.Nonempty) {δ : ℝ} (hd : 0 < δ)
    (he : ∀ A : Finset G, (∀ a ∈ A, P a) → (1+2*δ) * (A.card : ℝ) ≤ ((conjSet S A).card : ℝ))
    (f : G → ℝ) {A : Finset G} (hA : ∀ a ∈ A, P a) (hf : Function.support f ⊆ ↑A) :
    ∑ y ∈ conjSet S A, (conjWalk S f y)^2 ≤
      (1 - δ^2 / ((1+δ) * S.card)) * (∑ x ∈ A, (f x)^2) := by
  have hc : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hs
  have hv := conj_total_variance hs f hf
  have hvp : 0 ≤ (∑ x ∈ A, (f x)^2) - ∑ y ∈ conjSet S A, (conjWalk S f y)^2 := by
    apply nonneg_of_mul_nonneg_right _ hc
    rw [← hv]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have bound := conj_layer_bound he A hA (fun x => δ * (f x)^2)
    (fun y => (δ + δ^2) * (conjWalk S f y)^2 +
      (1+δ) * ∑ r ∈ S, (f (r⁻¹ * y * r) - conjWalk S f y)^2)
    (fun _ _ => mul_nonneg hd.le (sq_nonneg _))
    (fun _ h _ _ => conj_variance_upper hd f h _)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, hv] at bound
  have hz := mul_nonneg (show 0 ≤ δ + δ^2 by positivity) hvp
  rw [sub_mul, one_mul, ← mul_div_right_comm, le_sub_comm, div_le_iff₀ (by positivity)]
  linarith

/-- Exponential decay of the collision probability of the averageStep under
vertex expansion. No symmetry of the step set is needed. -/
theorem conj_heat_decay (h1 : (1 : G) ∈ S) (he : ConjExpands S P)
    (hinv : ∀ s ∈ S, ∀ h : G, P h → P (s*h*s⁻¹)) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ h : G, P h → ∀ n : ℕ,
      (∑ᶠ y : G, (((conjWalk S)^[n] (deltaAt h)) y)^2) ≤ ρ^n := by
  obtain ⟨ε, hε, he⟩ := he
  let δ := ε / 2
  have hd : 0 < δ := by dsimp [δ]; positivity
  have he' : ∀ A : Finset G, (∀ a ∈ A, P a) → (1+2*δ) * (A.card : ℝ) ≤ ((conjSet S A).card : ℝ) := by
    rwa [show 1+2*δ = 1+ε by dsimp [δ]; ring]
  let ρ := max 0 (1 - δ^2 / ((1+δ) * (S.card : ℝ)))
  have hs : S.Nonempty := ⟨1, h1⟩
  have hc : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hs
  have hr : 0 ≤ ρ := le_max_left _ _
  have hr' : ρ < 1 := max_lt zero_lt_one (sub_lt_self 1 (by positivity))
  refine ⟨ρ, hr, hr', fun h hh n => ?_⟩
  rw [finsum_eq_sum_of_support_subset (s := (conjSet S)^[n] {h})]
  · induction n with
    | zero =>
      simp [deltaAt]
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ' ρ n]
      refine (conj_energy_step hs hd he' _ (iterate_mem hinv hh n) (conj_walk_support S h n)).trans ?_
      exact mul_le_mul (le_max_right _ _) ih (Finset.sum_nonneg fun _ _ => sq_nonneg _) hr
  · intro y hy
    apply conj_walk_support S h n
    exact fun h => hy (by simp [h])

end GroupBetti.Burnside

end
