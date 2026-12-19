-- group-betti/GroupBetti/OrderRegular.lean
import GroupBetti.OrderApplications
import GroupBetti.GrowthLaw

/-! # The real-p order threshold needs no additional volume hypothesis
A positive admissible exponent itself forces exponential volume growth,
even upstairs, by comparing the quotient atoms to the original endpoints. -/
namespace GroupBetti.MW.Order
open Finset Real Overlap FC Filter
open scoped Classical ENNReal Pointwise Topology
noncomputable section

variable {G H Ω : Type*} [Group G] [Group H] [Fintype Ω] {μ : Law Ω}
    {X : Ω → G} {Y : Ω → H} {v : ℝ} {p : ℝ≥0∞}

theorem nontrivial_of_gap (h : 0 < log (1/kappa μ Y)) : Nontrivial H := by
  by_contra ht
  have hh := not_nontrivial_iff_subsingleton.mp ht
  have hk : kappa μ Y = 0 := by
    apply Tendsto.limsup_eq
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hm : masses μ Y n = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro _ ⟨x,_,hx,_⟩
      exact hx (hh.elim x 1)
    rw [root,maximumAtom,hm,Real.sSup_empty,zero_rpow (by positivity)]
  simp [hk] at h

variable [DecidableEq G]

theorem growth_of_gap (φ : G →* H) (h : 0 < log (1/kappa μ (φ ∘ X))) :
    HeatTransfer.ExpGrowth (HeatTransfer.push μ X).S := by
  have : Nontrivial H := nontrivial_of_gap h
  rw [one_div,log_inv] at h
  obtain ⟨c,hc,hc'⟩ := exists_between h
  have hk : kappa μ (φ ∘ X) < exp (-c) := by
    rw [← exp_log (kappa_pos μ (φ ∘ X)),exp_lt_exp]
    linarith
  obtain ⟨B,hB,hA⟩ := expAtoms_of_kappa hc hk
  obtain ⟨a,ha⟩ := exists_ne (1:H)
  let ν := HeatTransfer.push μ X
  refine ⟨B⁻¹,c,by positivity,hc,fun n => ?_⟩
  have hh (g : G) : HeatTransfer.W ν n g ≤ B * exp (-c*n) := by
    unfold HeatTransfer.W ν
    rw [← HeatTransfer.push_endpoint]
    apply le_trans ((μ.iid (Fin n)).mono ?_) ((hA n).regular ha (φ g))
    intro ω e
    unfold endpt
    rw [← e,map_walk]
    rfl
  have hb : (1:ℝ) ≤ ((ν.S^n).card:ℝ) * (B * exp (-c*n)) := by
    simpa only [HeatTransfer.W_mass,nsmul_eq_mul] using
      sum_le_card_nsmul (ν.S^n) (HeatTransfer.W ν n) (B * exp (-c*n)) (fun g _ => hh g)
  apply le_trans _ (Nat.cast_le.mpr (card_le_card (pow_subset_pow_left
    (show ν.S ⊆ ν.S ∪ ν.S⁻¹ from subset_union_left))))
  rw [neg_mul,exp_neg] at hb
  calc
    _ = (1:ℝ) / (B * (exp (c*n))⁻¹) := by field_simp
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr hb

/-- The first conclusion of Theorem 16, conditional only on the class,
generation and the stated numerical inequality at the actual κ. -/
theorem period (h : HasLpClass G p) (hp : 1 ≤ p.toReal) (hg : Generates μ X)
    (hv : 0 < v) (hgap : 2*(p.toReal-1)*v < log (1/kappa μ (proj G ∘ X))) :
    FastOrder μ (proj G ∘ X) v ∧ FastOrder μ X v := by
  have hpos : 0 < log (1/kappa μ (proj G ∘ X)) :=
    lt_of_le_of_lt (by positivity) hgap
  exact lp h hp hg (growth_of_gap (proj G) hpos).fast hv hgap

end
end GroupBetti.MW.Order
