-- group-betti/GroupBetti/ProbabilisticLaws.lean
import GroupBetti.DictionaryEstimates
import GroupBetti.Laws
import GroupBetti.LpLocal

/-! # Corollary 9 for reduced cohomology and arbitrary positive generating laws
Only infinite virtually cyclic groups need to be excluded at the endpoint. -/
namespace GroupBetti.MW
open Filter Finset Overlap
open scoped ENNReal Classical
variable {G Ω I : Type*} [Group G] [Fintype Ω] [Fintype I] {μ : Law Ω}
    {step : Ω → G} {w : FreeGroup I} {p : ℝ≥0∞} {k : ℕ}

/-- A nonzero class at one already rules out the finite virtually cyclic case. -/
theorem law_range [Fact (1 ≤ p)] (hp : 1 ≤ p.toReal) (hc : Nontrivial (ReducedLp G p))
    (hn : 1 < p.toReal ∨ ¬(Infinite G ∧ Group.IsVirtuallyCyclic G)) :
    1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G := by
  rcases hp.eq_or_lt with he | ht
  · have hpt : p ≠ ⊤ := by rintro rfl; simp at he
    have h1 : p = 1 :=
      (ENNReal.toReal_eq_toReal_iff' hpt ENNReal.one_ne_top).mp (by simpa using he.symm)
    subst p
    have h := (hasLpClass_iff hp).mpr hc
    obtain ⟨_,_,_,_,_,hi,_⟩ := h.one_tails
    rcases finite_or_infinite G with hf | hg
    · exact (hi (Set.toFinite _)).elim
    exact .inr fun hv => (hn.resolve_left (by norm_num)) ⟨hg,hv⟩
  exact .inl ht

theorem vanishing_of_probabilistic_law [DecidableEq G] [Fact (1 ≤ p)]
    (hp : 1 ≤ p.toReal) (hg : Generates μ step) (hw : ∀ i, 0 < μ.w i)
    (hn : 1 < p.toReal ∨ ¬(Infinite G ∧ Group.IsVirtuallyCyclic G))
    {u : FreeGroup (Fin k)} (hu : u ≠ 1)
    (hl : 0 < limsup (lawProbability μ step u) atTop) :
    Subsingleton (ReducedLp G p) := by
  by_contra h
  have hne := not_subsingleton_iff_nontrivial.mp h
  have hc := (quantitative hp hne hg hw (law_range hp hne hn)).limit
    (theta_pos G) hu
  exact hl.ne hc.limsup_eq.symm

end GroupBetti.MW
