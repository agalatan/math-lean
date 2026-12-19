-- group-betti/GroupBetti/VisiblePower.lean
import GroupBetti.VisibleStar
import Mathlib.Analysis.MeanInequalitiesPow

/-! # Visibility for arbitrary finite power sums -/
namespace GroupBetti.MW.Visible
open Finset Real Overlap
open scoped Classical
noncomputable section

variable {Ω G : Type*} [Fintype Ω] [Group G]
    (μ : Overlap.Law Ω) (step : Ω → G)

/-- Jensen on the next step, followed by Jensen on the block.
Thus a decaying atom bound suffices even without square summability. -/
theorem variance_power (f : G → ℝ) (y : G)
    {p C : ℝ} (hp : 1 ≤ p)
    (hC : ∀ x (B : Finset G), ∑ z ∈ B, |signal f (step x) z|^(2*p) ≤ C)
    (n j i : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (hatom : ∀ z, (μ.iid (Fin n)).pr (fun ω => seg (walk step ω) j (j+i) = z) ≤ r) :
    ((onPaths μ n).avg (fun ω => energy μ step f y (seg (walk step ω) j (j+i))))^p ≤ C * r := by
  let A := univ.image (fun ω : Fin n → Ω => seg (walk step ω) j (j+i))
  have em (z) : 0 ≤ energy μ step f y z :=
    sum_nonneg (fun x _ => mul_nonneg (μ.pos x) (sq_nonneg _))
  have hs : ∑ z ∈ A, (energy μ step f y z)^p ≤ C := by
    refine le_trans (sum_le_sum (fun z _ =>
      Real.rpow_arith_mean_le_arith_mean_rpow univ μ.w (fun x => (increment step f y z x)^2)
        (fun x _ => μ.pos x) μ.total (fun x _ => sq_nonneg _) hp)) ?_
    rw [sum_comm]
    calc
      _ ≤ ∑ x, μ.w x * C := by
        apply sum_le_sum
        intro x _
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (μ.pos x)
        have hi : Function.Injective (fun z : G => z⁻¹*y) := by
          intro z w hz
          exact inv_injective (mul_right_cancel hz)
        have hx := hC x (A.image (fun z => z⁻¹*y))
        rw [sum_image hi.injOn] at hx
        refine le_trans (sum_le_sum ?_) hx
        intro z _
        rw [rpow_mul (abs_nonneg _), rpow_two, sq_abs]
        exact le_rfl
      _ = C := by rw [← sum_mul, μ.total, one_mul]
  let ν := μ.iid (Fin n)
  refine le_trans (Real.rpow_arith_mean_le_arith_mean_rpow univ ν.w
    (fun ω => energy μ step f y (seg (walk step ω) j (j+i)))
    (fun x _ => ν.pos x) ν.total (fun x _ => em _) hp) ?_
  change expect ν (fun ω => (energy μ step f y (seg (walk step ω) j (j+i)))^p) ≤ _
  rw [expect_image ν (fun ω => seg (walk step ω) j (j+i))
    (fun z => (energy μ step f y z)^p) A (fun ω => mem_image_of_mem _ (mem_univ ω)), mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs hr)
  rw [mul_sum]
  exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hatom z) (rpow_nonneg (em z) _)

/-- First-half visibility for all finite exponents at least two.
The time exponent θ is unchanged, only the rate constants change. -/
theorem visibility_power (f : G → ℝ) (y : G)
    {p C A c θ : ℝ} (hp : 1 ≤ p) (hA : 0 ≤ A) (hc : 0 < c) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hmean : ∀ z, expect μ (fun x => signal f (step x) z) = 0)
    (hfirst : 0 < expect μ (fun x => |signal f (step x) y|))
    (hC : ∀ x (B : Finset G), ∑ z ∈ B, |signal f (step x) z|^(2*p) ≤ C)
    (hatom : ∀ i z, (μ.iid (Fin i)).pr (fun ω => walk step ω i = z) ≤
      A * exp (-c * (i:ℝ)^θ)) :
    ∃ δ ρ b K : ℝ, 0 < δ ∧ 0 < ρ ∧ 0 < b ∧ 0 < K ∧
      ∀ (n : ℕ) (u : G → ℝ), (μ.iid (Fin n)).pr (fun ω =>
        (((Icc 1 (n/2)).filter (fun j =>
           δ < |signal f (walk step ω n) (walk step ω j * y) - u (walk step ω j * y)|)).card : ℝ)
             < ρ * n) ≤ K * exp (-(b * (n:ℝ)^θ)) := by
  have hp0 : 0 < p := by linarith
  have hC0 : 0 ≤ C := by
    by_cases h : Nonempty Ω
    · simpa using hC (Classical.choice h) ∅
    · have : IsEmpty Ω := not_nonempty_iff.mp h
      simp [expect] at hfirst
  refine visibility_of_energy μ step f y (rpow_nonneg hA p⁻¹)
    (mul_pos hc (inv_pos.mpr hp0)) hθ hθ1 hmean hfirst (rpow_nonneg hC0 p⁻¹) ?_
  intro n j i hi
  have hh (z : G) : (μ.iid (Fin n)).pr (fun ω => seg (walk step ω) j (j+i) = z) ≤
       A * exp (-c * (i:ℝ)^θ) := by
    rw [block_law μ step (show j ≤ j+i by omega) hi.le (fun x => x = z),
      Nat.add_sub_cancel_left]
    exact hatom _ _
  have hx := variance_power μ step f y hp hC n j i (by positivity) hh
  have he : 0 ≤ (onPaths μ n).avg (fun ω => energy μ step f y (seg (walk step ω) j (j+i))) :=
    avg_nonneg _ (fun ω => sum_nonneg (fun x _ => mul_nonneg (μ.pos x) (sq_nonneg _)))
  have ht := rpow_le_rpow (rpow_nonneg he p) hx (inv_pos.mpr hp0).le
  rw [rpow_rpow_inv he hp0.ne', mul_rpow hC0 (by positivity),
    mul_rpow hA (by positivity), ← exp_mul] at ht
  rwa [show -c * (i:ℝ)^θ * p⁻¹ = -(c*p⁻¹) * (i:ℝ)^θ by ring] at ht

end
end GroupBetti.MW.Visible
