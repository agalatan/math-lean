-- group-betti/GroupBetti/OrderRegular.lean
import GroupBetti.OrderApplications
import GroupBetti.GrowthLaw

/-! # A positive conjugation gap excludes the trivial group -/
namespace GroupBetti.MW.Order
open Finset Real Overlap FC Filter
open scoped Classical ENNReal Pointwise Topology
noncomputable section

variable {H Ω : Type*} [Group H] [Fintype Ω] {μ : Law Ω} {Y : Ω → H}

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

end
end GroupBetti.MW.Order
