-- group-betti/GroupBetti/GrowthLaw.lean
import GroupBetti.HeatTransferExponential

/-! # Exact endpoint distribution on finite products of the step support -/
noncomputable section
namespace GroupBetti.MW.HeatTransfer
open Finset
open scoped Pointwise Classical

variable {G : Type*} [Group G] (μ : StepMeasure G) [DecidableEq G]

def W (μ : StepMeasure G) (n : ℕ) (g : G) := kernel μ n g 1

theorem W_zero (g : G) : W μ 0 g = if g = 1 then 1 else 0 := by
  simp [W,kernel,eq_comm]

omit [DecidableEq G] in
theorem W_succ (n : ℕ) (g : G) :
    W μ (n+1) g = ∑ s ∈ μ.S, μ.w s * W μ n (s⁻¹*g) := by
  simp [W,kernel,Function.iterate_succ_apply',P]

theorem W_nonneg (n : ℕ) (g : G) : 0 ≤ W μ n g := by
  induction n generalizing g with
  | zero => rw [W_zero]; split <;> norm_num
  | succ n ih =>
    rw [W_succ]
    exact sum_nonneg fun s hs => mul_nonneg (μ.pos s hs) (ih _)

theorem W_off (n : ℕ) (g : G) (hg : g ∉ μ.S^n) : W μ n g = 0 := by
  induction n generalizing g with
  | zero => simp at hg; simp [W_zero,hg]
  | succ n ih =>
    rw [W_succ]
    refine sum_eq_zero fun s hs => mul_eq_zero_of_right _ (ih _ ?_)
    intro ht
    apply hg
    rw [pow_succ']
    exact Finset.mem_mul.mpr ⟨s,hs,_,ht,by simp⟩

theorem W_shift (n : ℕ) {s : G} (hs : s ∈ μ.S) (f : G → ℝ) :
    ∑ g ∈ μ.S^(n+1), W μ n (s⁻¹*g) * f g =
      ∑ g ∈ μ.S^n, W μ n g * f (s*g) := by
  let A := (μ.S^n).image (fun x => s*x)
  have ht : A ⊆ μ.S^(n+1) := by
    intro g hg
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
    rw [pow_succ']
    exact Finset.mem_mul.mpr ⟨s,hs,x,hx,rfl⟩
  have hi : Function.Injective (fun x : G => s*x) := fun _ _ he => mul_left_cancel he
  rw [← sum_subset ht, sum_image hi.injOn]
  · simp
  · intro g _ hg
    apply mul_eq_zero_of_left
    apply W_off
    exact fun hx => hg <| mem_image.mpr ⟨s⁻¹*g,hx,by simp⟩

theorem W_sum (n : ℕ) (f : G → ℝ) :
    ∑ g ∈ μ.S^(n+1), W μ (n+1) g * f g =
      ∑ s ∈ μ.S, μ.w s * ∑ g ∈ μ.S^n, W μ n g * f (s*g) := by
  simp_rw [W_succ,sum_mul,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  rw [← mul_sum,W_shift μ n hs f]

theorem W_mass (n : ℕ) : ∑ g ∈ μ.S^n, W μ n g = 1 := by
  induction n with
  | zero => simp [W_zero]
  | succ n ih =>
    simpa [ih,μ.mass] using W_sum μ n (fun _ => 1)
end GroupBetti.MW.HeatTransfer
