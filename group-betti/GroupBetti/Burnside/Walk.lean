-- group-betti/GroupBetti/Burnside/Walk.lean
import GroupBetti.Statement.Hilbert

/-! # Finite averageStep kernels and centered cocycle averages -/

noncomputable section

namespace GroupBetti.Burnside
open scoped Pointwise
variable {G : Type*} [Group G] [DecidableEq G]

def averageStep (S : Finset G) (f : G → ℝ) (y : G) : ℝ :=
  (∑ s ∈ S, f (s⁻¹ * y)) / S.card

def deltaOne (y : G) : ℝ := if y = 1 then 1 else 0

theorem walk_support (S : Finset G) (n : ℕ) :
    Function.support ((averageStep S)^[n] (deltaOne (G := G))) ⊆ ↑(S ^ n) := by
  induction n with
  | zero =>
    simp [Function.support, deltaOne]
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    intro y hy
    by_contra hn
    have hz (s : G) (hs : s ∈ S) : ((averageStep S)^[n] deltaOne) (s⁻¹ * y) = 0 := by
      by_contra h
      have hh := Finset.mul_mem_mul hs (Finset.mem_coe.mp (ih h))
      exact hn (Finset.mem_coe.mpr (by simpa only [mul_inv_cancel_left] using hh))
    exact hy (by rw [averageStep, Finset.sum_eq_zero hz, zero_div])

end GroupBetti.Burnside

/-! Finite distributions with zero cocycle mean from the left random averageStep. -/

namespace GroupBetti.Burnside

open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {S : Finset G}

/-- Disintegrate a averageStep by its first step, with a vector-valued test function. -/
theorem walk_expectation_succ (S : Finset G) (n : ℕ)
    {V : Type*} [AddCommMonoid V] [Module ℝ V] (f : G → V) :
    (∑ y ∈ S ^ (n + 1), ((averageStep S)^[n + 1] deltaOne) y • f y) =
      (S.card : ℝ)⁻¹ • ∑ s ∈ S, ∑ z ∈ S ^ n, ((averageStep S)^[n] deltaOne) z • f (s * z) := by
  rw [Function.iterate_succ_apply', pow_succ']
  simp only [averageStep, div_eq_inv_mul, mul_smul, Finset.sum_smul]
  rw [← Finset.smul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun s hs => ?_
  have hi : (S ^ n).image (fun x => s * x) ⊆ S * S ^ n :=
    Finset.image_subset_iff.mpr fun _ hz => Finset.mul_mem_mul hs hz
  rw [← Finset.sum_subset hi, Finset.sum_image (mul_right_injective s).injOn]
  · simp
  · intro y _ hnot
    have hz : ((averageStep S)^[n] deltaOne) (s⁻¹ * y) = 0 := by
      by_contra hn
      exact hnot (Finset.mem_image.mpr
        ⟨_, Finset.mem_coe.mp (walk_support S n hn), mul_inv_cancel_left s y⟩)
    rw [hz, zero_smul]

theorem walk_total (hS : S.Nonempty) (n : ℕ) :
    (∑ y ∈ S ^ n, ((averageStep S)^[n] deltaOne) y) = 1 := by
  induction n with
  | zero => simp [deltaOne]
  | succ n ih =>
    have h : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
    simpa [smul_eq_mul, ih, h.ne'] using walk_expectation_succ S n (fun _ => (1 : ℝ))

theorem walk_nonnegative (S : Finset G) (n : ℕ) (g : G) :
    0 ≤ ((averageStep S)^[n] deltaOne) g := by
  induction n generalizing g with
  | zero =>
    simp only [Function.iterate_zero_apply, deltaOne]
    split <;> simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', averageStep]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => ih _) (Nat.cast_nonneg _)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {π : Rep G E} {b : G → E}

omit [DecidableEq G] in
private theorem cocycle_at_one (hb : Cocycle π b) : b 1 = 0 := by
  have h := hb 1 1
  simpa using h

theorem walk_mean (hb : Cocycle π b) (hS : S.Nonempty) (hmean : ∑ s ∈ S, b s = 0)
    (n : ℕ) : (∑ y ∈ S ^ n, ((averageStep S)^[n] deltaOne) y • b y) = 0 := by
  induction n with
  | zero => simp [deltaOne, ite_smul, cocycle_at_one hb]
  | succ n ih =>
    rw [walk_expectation_succ]
    have hs (s : G) :
        (∑ z ∈ S ^ n, ((averageStep S)^[n] deltaOne) z • b (s * z)) = b s := by
      simp only [hb s, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, walk_total hS,
        one_smul, ← LinearIsometryEquiv.map_smul, ← map_sum, ih, map_zero, add_zero]
    simp only [hs, hmean, smul_zero]

theorem norm_le_length (hb : Cocycle π b) {L : ℝ} (hL : ∀ s ∈ S, ‖b s‖ ≤ L)
    (n : ℕ) : ∀ y ∈ S ^ n, ‖b y‖ ≤ (n : ℝ) * L := by
  induction n with
  | zero => simp [cocycle_at_one hb]
  | succ n ih =>
    rw [pow_succ']
    intro y hy
    obtain ⟨s, hs, z, hz, rfl⟩ := Finset.mem_mul.mp hy
    rw [hb]
    apply (norm_add_le _ _).trans
    rw [LinearIsometryEquiv.norm_map, Nat.cast_succ, add_mul, one_mul, add_comm _ L]
    exact add_le_add (hL s hs) (ih z hz)

/-- Harmonic cocycles admit centered finite samples with exponentially small
collision probability and at most linear norm growth. -/
theorem diffuse_of_heat (hb : Cocycle π b) (h1 : (1 : G) ∈ S)
    (hmean : ∑ s ∈ S, b s = 0) {ρ : ℝ}
    (hd : ∀ n : ℕ, (∑ᶠ y : G, (((averageStep S)^[n] deltaOne) y)^2) ≤ ρ^n) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ n : ℕ, ∃ (A : Finset G) (p : G → ℝ),
      (∀ g ∈ A, 0 ≤ p g) ∧ (∑ g ∈ A, p g) = 1 ∧ (∑ g ∈ A, p g ^2) ≤ ρ^n ∧
      (∑ g ∈ A, p g • b g) = 0 ∧ (∀ g ∈ A, ‖b g‖ ≤ (n : ℝ) * L) := by
  have hS : S.Nonempty := ⟨1, h1⟩
  obtain ⟨s, _, hs⟩ := S.exists_max_image (fun x => ‖b x‖) hS
  refine ⟨‖b s‖, norm_nonneg _, fun n => ⟨S ^ n, (averageStep S)^[n] deltaOne,
    fun g _ => walk_nonnegative S n g, walk_total hS n, ?_,
    walk_mean hb hS hmean n, norm_le_length hb hs n⟩⟩
  have h := hd n
  rwa [finsum_eq_sum_of_support_subset _ (s := S ^ n)
    (by rw [Function.support_pow _ (by decide : 2 ≠ 0)]; exact walk_support _ _)] at h

end GroupBetti.Burnside

end
