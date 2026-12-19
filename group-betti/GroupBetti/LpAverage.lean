-- group-betti/GroupBetti/LpAverage.lean
import GroupBetti.ReducedLp
import GroupBetti.Sublinear

/-! # Uniform decay for averages of distinct regular translates -/
namespace GroupBetti.MW
open HeatTransfer Finset Filter Real
open scoped ENNReal

theorem lp_average {G : Type*} [Group G] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p.toReal) (v : Seq G p) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset G, n = A.card →
      ‖∑ g ∈ A, lpRegular G p g v‖ ≤ ε*n := by
  classical
  let f (x : G) := ‖v x‖
  have hf (x) : 0 ≤ f x := norm_nonneg _
  have hp0 : 0 < p.toReal := by linarith
  have hs : Summable (fun x => f x ^ p.toReal) := (lp.memℓp v).summable hp0
  let η := (ε ^ p.toReal / 2) / 2^p.toReal
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨K,hK⟩ := finite_tail hf hs hη
  let C := (K.card:ℝ)*(2*(∑ y ∈ K, f y))^p.toReal
  have hlim : Tendsto (fun n : ℕ => (n:ℝ)^(p.toReal-1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hp)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (eventually_ge_atTop (C / (ε^p.toReal / 2))),
    eventually_ge_atTop 1] with n hn hn' A hA
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr hn'
  refine lp.norm_le_of_forall_sum_le hp0 (by positivity) ?_
  intro F
  have hw (x : G) : ‖(∑ g ∈ A, lpRegular G p g v) x‖ ≤ ∑ g ∈ A, f (g⁻¹*x) := by
    simp only [lp.coeFn_sum,Finset.sum_apply,lpRegular_apply]
    exact norm_sum_le _ _
  refine le_trans (sum_le_sum (fun x _ => rpow_le_rpow (norm_nonneg _) (hw x) hp0.le))
    ((convolution_bound hp hf hK hη A F hn' hA.ge).trans ?_)
  have hu := (div_le_iff₀ (by positivity : 0 < ε^p.toReal / 2)).mp hn
  rw [Real.rpow_sub_one hn0.ne'] at hu
  have hnC : (n:ℝ)*C ≤ (n:ℝ)^p.toReal * (ε^p.toReal/2) := by
    refine (mul_le_mul_of_nonneg_left hu hn0.le).trans (le_of_eq ?_)
    field_simp
  have heq : 2^p.toReal * η = ε^p.toReal/2 := by
    unfold η; rw [mul_div_cancel₀ _ (by positivity)]
  rw [Real.mul_rpow he.le hn0.le,heq]
  change (n:ℝ)*C + _ ≤ _
  linarith

end GroupBetti.MW
