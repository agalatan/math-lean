-- BurnsideCocycles/Decay.lean
import BurnsideCocycles.Cyclic
import BurnsideCocycles.Moment
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Topology.Order.IntermediateValue

/-! Exponential norm decay for diffuse averages of a summable diagonal test vector. -/
noncomputable section
namespace Burnside
open Finset
open scoped RealInnerProductSpace
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {π : Rep G E}

private theorem scalar_cut {p x ε : ℝ} {q : ℕ}
    (hp : 0 ≤ p) (hx : 0 ≤ x) (hε : 0 ≤ ε) (hc : p ≤ ε ^ (q + 1)) :
    p * x ≤ p * ε + ε * x ^ (q + 1) := by
  rcases le_total x ε with h|h
  · exact (mul_le_mul_of_nonneg_left h hp).trans (le_add_of_nonneg_right (by positivity))
  · have h' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε h q) hε
    rw [pow_succ'] at hc
    exact (mul_le_mul_of_nonneg_right (hc.trans h') hx).trans (by
      rw [mul_assoc, ← pow_succ]
      exact le_add_of_nonneg_left (by positivity))

omit [Group G] in
private theorem mean_le {A : Finset G} {p : G → ℝ} (hp : ∀ g ∈ A, 0 ≤ p g)
    (ht : ∑ g ∈ A, p g = 1) {f : G → ℝ} {C : ℝ} (hf : ∀ g ∈ A, f g ≤ C) :
    ∑ g ∈ A, p g * f g ≤ C := by
  calc
    _ ≤ ∑ g ∈ A, p g * C :=
      sum_le_sum fun g hg => mul_le_mul_of_nonneg_left (hf g hg) (hp g hg)
    _ = _ := by rw [← sum_mul, ht, one_mul]

private theorem diagonal_bound {ξ : E} {q : ℕ} {M t : ℝ}
    (hm : ∀ F : Finset G, ∑ g ∈ F, |⟪π g ξ, ξ⟫| ^ (q + 1) ≤ M)
    {A : Finset G} {p : G → ℝ} (hp : ∀ g ∈ A, 0 ≤ p g) (ht : ∑ g ∈ A, p g = 1)
    (hc : ∀ g ∈ A, p g ≤ (t^2)^(q+1)) {u : G → G} (hu : Function.Injective u) :
    (∑ g ∈ A, p g * ⟪π (u g) ξ, ξ⟫) ≤ (1+M) * t^2 := by
  classical
  have hh := hm (A.image u)
  rw [sum_image hu.injOn] at hh
  calc
    _ ≤ ∑ g ∈ A, (p g * t^2 + t^2 * |⟪π (u g) ξ, ξ⟫| ^ (q + 1)) :=
      sum_le_sum fun g hg => (mul_le_mul_of_nonneg_left (le_abs_self _) (hp g hg)).trans
        (scalar_cut (hp g hg) (abs_nonneg _) (sq_nonneg _) (hc g hg))
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, ht, ← mul_sum, add_mul, mul_comm M]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (sq_nonneg _))

private theorem test_bound {ξ : E} {q : ℕ} {M t : ℝ}
    (hm : ∀ F : Finset G, ∑ g ∈ F, |⟪π g ξ, ξ⟫| ^ (q + 1) ≤ M)
    {A : Finset G} {p : G → ℝ} (hp : ∀ g ∈ A, 0 ≤ p g) (ht : ∑ g ∈ A, p g = 1)
    (ht0 : 0 ≤ t) (hc : ∀ g ∈ A, p g ≤ (t^2)^(q+1)) {u : G → G}
    (hu : Function.Injective u) :
    ‖∑ g ∈ A, p g • π (u g) ξ‖ ≤ Real.sqrt (1+M) * t := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have hm0 : 0 ≤ M := by simpa using hm ∅
  rw [mul_pow, Real.sq_sqrt (by positivity), ← real_inner_self_eq_norm_sq]
  simp only [inner_sum, real_inner_smul_right, sum_inner, real_inner_smul_left, ← mul_sum]
  refine mean_le hp ht fun h _ => ?_
  have hi : Function.Injective (fun g => (u h)⁻¹ * u g) :=
    (mul_right_injective (u h)⁻¹).comp hu
  have he (g : G) : ⟪π (u g) ξ, π (u h) ξ⟫ = ⟪π ((u h)⁻¹ * u g) ξ, ξ⟫ := by
    rw [← (π (u h)⁻¹).inner_map_map (π (u g) ξ) (π (u h) ξ), ← rep_mul, ← rep_mul]
    simp
  simp_rw [he]
  exact diagonal_bound hm hp ht hc hi


/-- The diagonal coefficient hypothesis gives a bound uniform over injective
transformations of a probability distribution with exponentially small collisions. -/
theorem moment_decay {ξ : E} (hξ : FiniteMoment π ξ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hr : ρ < 1) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 ≤ r ∧ r < 1 ∧ ∀ (n : ℕ) (A : Finset G) (p : G → ℝ),
      (∀ g ∈ A, 0 ≤ p g) → (∑ g ∈ A, p g) = 1 → (∑ g ∈ A, p g ^2) ≤ ρ^n →
      ∀ f : G → G, Function.Injective f → ‖∑ g ∈ A, p g • π (f g) ξ‖ ≤ C * r^n := by
  obtain ⟨q, hq⟩ := hξ
  let M := ∑' g : G, |⟪π g ξ, ξ⟫| ^ (q + 1)
  have hm (F : Finset G) : ∑ g ∈ F, |⟪π g ξ, ξ⟫| ^ (q + 1) ≤ M :=
    hq.sum_le_tsum F (fun _ _ => by positivity)
  let d := 2 * ((q+1) * 2)
  have hd : d ≠ 0 := by dsimp [d]; positivity
  obtain ⟨r, hrange, hroot⟩ := intermediate_value_Icc (zero_le_one' ℝ)
    (f := fun t : ℝ => t^d) (continuous_id.pow d).continuousOn
    (show ρ ∈ Set.Icc ((0:ℝ)^d) (1^d) by simpa [hd] using And.intro hρ hr.le)
  change r^d = ρ at hroot
  have hr0 : 0 ≤ r := hrange.1
  have hr1 : r < 1 := hrange.2.lt_of_ne (by
    intro he
    rw [he, one_pow] at hroot
    exact hr.ne hroot.symm)
  refine ⟨Real.sqrt (1 + M), r, Real.sqrt_nonneg _, hr0, hr1,
    fun n A p hp ht hs f hf => test_bound hm hp ht (pow_nonneg hr0 n) ?_ hf⟩
  intro g hg
  apply (sq_le_sq₀ (hp g hg) (by positivity)).mp
  have hg' := (single_le_sum (f := fun y => p y ^ 2)
    (fun y _ => sq_nonneg (p y)) hg).trans hs
  rwa [← pow_mul, ← pow_mul, pow_right_comm, hroot]

end Burnside

