-- group-betti/GroupBetti/RandomRecurrence.lean
import GroupBetti.RandomBase
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! # Recurrence for finite arrays of translates
At each scale the translates of the failure set are pairwise disjoint.
The resulting summable measure bounds require no independence. -/
noncomputable section
namespace GroupBetti.MW.VN
open Filter MeasureTheory
open scoped ENNReal Classical
variable {G Ω : Type*} [Group G] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]

theorem RandomVN.returns {K : Subgroup G} (B : RandomVN G P K) (Y : ∀ n, Idx n → K)
    {A : Set Ω} (hA : MeasurableSet A) :
    ∀ᵐ ω ∂P, ω ∈ A → ∀ᶠ n in atTop, ∃ i : Ed n, B.T (diffAt Y n i)⁻¹ ω ∈ A := by
  let D (n : ℕ) := A \ ⋃ i : Ed n, (B.T (diffAt Y n i)⁻¹) ⁻¹' A
  have hD (n) : MeasurableSet (D n) := hA.diff
    (MeasurableSet.iUnion fun _ => hA.preimage (B.mp _).measurable)
  have bound (n : ℕ) : P (D n) ≤ (2⁻¹ : ℝ≥0∞)^n := by
    let W (i : Idx n) := (B.T (Y n i)⁻¹) ⁻¹' D n
    have hm (i) : MeasurableSet (W i) := (hD n).preimage (B.mp _).measurable
    have hd : Pairwise (Function.onFun Disjoint W) := by
      intro i j hij
      apply Set.disjoint_left.mpr
      intro ω hi hj
      change B.T (Y n i)⁻¹ ω ∈ D n at hi
      change B.T (Y n j)⁻¹ ω ∈ D n at hj
      apply hi.2
      apply Set.mem_iUnion.mpr
      refine ⟨⟨(i,j),hij⟩,?_⟩
      change B.T ((Y n i)⁻¹ * Y n j)⁻¹ (B.T (Y n i)⁻¹ ω) ∈ A
      rw [← B.mul,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel,mul_one]
      exact hj.1
    have hp (i) : P (W i) = P (D n) := (B.mp _).measure_preimage (hD n).nullMeasurableSet
    have hu := measure_mono (μ:=P) (Set.subset_univ (⋃ i, W i))
    rw [measure_iUnion hd hm,measure_univ,tsum_fintype] at hu
    simp only [hp,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
    refine le_trans (b:=(size n : ℝ≥0∞)⁻¹) ?_ ?_
    · rw [← one_div, ENNReal.le_div_iff_mul_le (.inr one_ne_zero) (.inr ENNReal.one_ne_top),mul_comm]
      exact hu
    · rw [← ENNReal.inv_pow,ENNReal.inv_le_inv]
      simp only [size,Nat.cast_pow,Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
  have hs : (∑' n, P (D n)) ≠ ⊤ := by
    refine ne_of_lt ((tsum_le_tsum (f := fun n => P (D n)) (g := fun n => (2⁻¹ : ℝ≥0∞)^n) bound).trans_lt ?_)
    rw [ENNReal.tsum_geometric_two]
    norm_num
  filter_upwards [ae_eventually_notMem hs] with ω hω h
  filter_upwards [hω] with n hn
  exact Set.mem_iUnion.mp (show ω ∈ ⋃ i : Ed n, (B.T (diffAt Y n i)⁻¹) ⁻¹' A from
    Classical.byContradiction fun hh => hn ⟨h,hh⟩)

end GroupBetti.MW.VN
