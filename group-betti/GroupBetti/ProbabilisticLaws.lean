-- group-betti/GroupBetti/ProbabilisticLaws.lean
import GroupBetti.DictionaryEstimates
import GroupBetti.Laws
import GroupBetti.LpLocal

/-! # Corollary 9 for reduced cohomology and arbitrary positive generating laws
For the endpoint exponent the exceptional family can be reduced from
virtually nilpotent to virtually cyclic groups. -/
namespace GroupBetti.MW
open Filter Finset Overlap
open scoped ENNReal Classical
variable {G Ω I : Type*} [Group G] [Fintype Ω] [Fintype I] {μ : Law Ω}
    {step : Ω → G} {w : FreeGroup I} {p : ℝ≥0∞} {k : ℕ}

theorem vanishing_of_probabilistic_law [DecidableEq G] [Fact (1 ≤ p)]
    (hp : 1 ≤ p.toReal) (hg : Generates μ step) (hw : ∀ i, 0 < μ.w i)
    (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G)
    {u : FreeGroup (Fin k)} (hu : u ≠ 1)
    (hl : 0 < limsup (lawProbability μ step u) atTop) :
    Subsingleton (ReducedLp G p) := by
  by_contra h
  have hc := (quantitative hp (not_subsingleton_iff_nontrivial.mp h) hg hw hn).limit
    (theta_pos G) hu
  exact hl.ne hc.limsup_eq.symm

theorem positive_limsup_one [DecidableEq G]
    (hg : Generates μ step) (hw : ∀ i, 0 < μ.w i)
    (hn : ¬Group.IsVirtuallyCyclic G)
    {u : FreeGroup (Fin k)} (hu : u ≠ 1)
    (hl : 0 < limsup (lawProbability μ step u) atTop) :
    Subsingleton (ReducedLp G 1) :=
  vanishing_of_probabilistic_law (by norm_num) hg hw (.inr hn) hu hl

theorem HasLpClass.lawless_all [Group.FG G] (h : HasLpClass G p) (hp : 1 ≤ p.toReal)
    (hn : ¬Group.IsVirtuallyCyclic G) (hw : w ≠ 1) :
    ∃ X : I → G, FreeGroup.lift X w ≠ 1 := by
  obtain ⟨U,h1,_,hg⟩ := Burnside.exists_symmetric_generators G
  let μ := Overlap.uniform U ⟨1,h1⟩
  have hw' (a : U) : 0 < μ.w a := inv_pos.mpr (Nat.cast_pos.mpr (card_pos.mpr ⟨1,h1⟩))
  have hgen : Generates μ (fun s : U => s.val) := by
    apply top_unique
    rw [← hg]
    apply Subgroup.closure_mono
    intro x hx
    exact mem_image.mpr ⟨⟨x,hx⟩,mem_filter.mpr ⟨mem_univ _,hw' _⟩,rfl⟩
  exact (risk_of_growth_dichotomy h hp hgen hw' hn).lawless (by norm_num) I w hw

theorem vanishing_of_law_fg [Group.FG G] [Fact (1 ≤ p)] (hp : 1 ≤ p.toReal)
    (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G)
    (hw : w ≠ 1) (hlaw : ∀ X : I → G, FreeGroup.lift X w = 1) :
    Subsingleton (ReducedLp G p) := by
  rcases hn with hp' | hn
  · exact reducedLp_vanishing_global hp' hw hlaw
  refine (reducedLp_subsingleton_iff hp).mpr fun h => ?_
  obtain ⟨X,hX⟩ := h.lawless_all hp hn hw
  exact hX (hlaw X)

theorem ordinary_law_one [Group.FG G] (hn : ¬Group.IsVirtuallyCyclic G)
    (hw : w ≠ 1) (hlaw : ∀ X : I → G, FreeGroup.lift X w = 1) :
    Subsingleton (ReducedLp G 1) := vanishing_of_law_fg (by norm_num) (.inr hn) hw hlaw

/-- The endpoint also holds without finite generation whenever some
finitely generated subgroup is not virtually cyclic. -/
theorem vanishing_of_law_local [Fact (1 ≤ p)] (hp : 1 ≤ p.toReal)
    (hn : 1 < p.toReal ∨ ¬∀ K : Subgroup G, Group.FG K → Group.IsVirtuallyCyclic K)
    (hw : w ≠ 1) (hlaw : ∀ X : I → G, FreeGroup.lift X w = 1) :
    Subsingleton (ReducedLp G p) := by
  rcases hn with hp' | hn
  · exact reducedLp_vanishing_global hp' hw hlaw
  refine (reducedLp_subsingleton_iff hp).mpr fun h => ?_
  obtain ⟨T,hT⟩ := h.local_detection (zero_lt_one.trans_le hp)
  apply hn
  intro K hK
  obtain ⟨S,hS,hfin⟩ := (Subgroup.fg_iff K).mp ((Group.fg_iff_subgroup_fg K).mp hK)
  let H := Subgroup.closure ((T : Set G) ∪ S)
  have hfg : Group.FG H := (Group.fg_iff_subgroup_fg _).mpr
    ((Subgroup.fg_iff _).mpr ⟨_,rfl,T.finite_toSet.union hfin⟩)
  have hle : K ≤ H := by
    rw [← hS]
    exact Subgroup.closure_mono Set.subset_union_right
  have ha : HasLpClass H p := hT H (fun x hx => Subgroup.subset_closure (.inl hx))
  have hv : Group.IsVirtuallyCyclic H := by
    by_contra hv
    obtain ⟨X,hX⟩ := ha.lawless_all hp hv hw
    apply hX
    apply H.subtype_injective
    have hh := FreeGroup.lift_unique (f:=H.subtype ∘ X) (H.subtype.comp (FreeGroup.lift X))
      (fun x => by simp) (x:=w)
    exact hh.trans ((hlaw _).trans (map_one _).symm)
  exact Group.IsVirtuallyCyclic.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)

end GroupBetti.MW
