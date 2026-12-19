-- group-betti/GroupBetti/Persistence.lean
import GroupBetti.Coset
import GroupBetti.OneGlobal
import GroupBetti.HarmonicReplacement
import GroupBetti.SymmetricRate
import Mathlib.GroupTheory.Torsion

/-! # Torsion at the endpoint and persistence through the Hilbert exponent

The cut and growth arguments are only needed on a single finitely generated
subgroup. Its expansion constant works on the ambient group by summing
over right cosets. This preserves the original cocycle under increase of p.
-/
namespace GroupBetti.MW
open Finset
open scoped ENNReal Classical lp
variable {G : Type*} [Group G] {p q : ℝ≥0∞}

/-- No cardinality, generation or uniform order bound is required. -/
theorem torsion_one_zero (ht : IsMulTorsion G) : Subsingleton (ReducedLp G 1) := by
  apply (reducedLp_subsingleton_iff (by norm_num)).mpr
  intro hc
  obtain ⟨T,hT⟩ := hc.local_detection (by norm_num)
  let H := Subgroup.closure (T : Set G)
  have : Group.FG H := (Group.fg_iff_subgroup_fg _).mpr
    ((Subgroup.fg_iff _).mpr ⟨_,rfl,T.finite_toSet⟩)
  obtain ⟨_,hi,hj,ha⟩ := (hT H (fun x hx => Subgroup.subset_closure hx)).one_cut
  obtain ⟨_,_,_,_,t,ht',x,hx,hn⟩ := Ends.Cut.nest ha hi hj
  exact Ends.crossing_infinite ht' hx hn (ht.subgroup H t)

variable [Fact (1 ≤ p)]

/-- Symmetric heat replacement in exponent two forces expansion. -/
private theorem expand_fg [Group.FG G] [DecidableEq G]
    (hp : 1 ≤ p.toReal) (h2 : p.toReal ≤ 2)
    (hne : Nontrivial (ReducedLp G p)) (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G) :
    Nonamenable G := by
  obtain ⟨S,h1,hs,hg⟩ := Burnside.exists_symmetric_generators G
  refine ⟨S,?_⟩
  by_contra he
  rcases h2.eq_or_lt with heq | hlt
  · have hpt : p ≠ ⊤ := by rintro rfl; norm_num at hp
    have hp2 : p = 2 := (ENNReal.toReal_eq_toReal_iff' hpt (by norm_num)).mp
      (by simpa using heq)
    subst p
    obtain ⟨b,hb,hh,g,hne'⟩ :=
      (class_of_reduced (reduced_two_iff.mpr hne)).harmonic hs hg
    exact hne' (Burnside.folner_regular S h1 hs hg he b hb hh g)
  let μ := Overlap.uniform S ⟨1,h1⟩
  have hw : 0 < (S.card:ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (card_pos.mpr ⟨1,h1⟩))
  have hgen : Generates μ (fun s : S => s.val) := by
    apply top_unique
    rw [← hg]
    apply Subgroup.closure_mono
    intro x hx
    exact mem_image.mpr ⟨⟨x,hx⟩,mem_filter.mpr ⟨mem_univ _,hw⟩,rfl⟩
  obtain ⟨b,hb,hh,hm,g,x,hx⟩ := (regular_harmonic_replacement hp hne hgen hn).2 2 (by simpa using hlt)
  let B : G → ℓ²(G,ℝ) := fun s => ⟨b s,hm s⟩
  have hB : Burnside.Cocycle (Burnside.regular G) B := by
    intro s t
    exact lp.ext (funext (hb s t))
  have hz : ∑ s ∈ S, B s = 0 := by
    apply lp.ext
    funext y
    have h := hh y
    change ∑ s : S, (S.card:ℝ)⁻¹ * b s.val y = 0 at h
    rw [sum_coe_sort S (fun s => (S.card:ℝ)⁻¹ * b s y),← mul_sum] at h
    simp only [lp.coeFn_sum,Finset.sum_apply,lp.coeFn_zero,Pi.zero_apply]
    exact (mul_eq_zero.mp h).resolve_left hw.ne'
  exact hx (congrArg (fun z : ℓ²(G,ℝ) => z x) (Burnside.folner_regular S h1 hs hg he B hB hz g))

/-- The non-virtually-cyclic exception only concerns the endpoint.
The assertion holds even if G has no countable generating set. -/
theorem expansion_le_two [DecidableEq G] (hp : 1 ≤ p.toReal) (h2 : p.toReal ≤ 2)
    (hne : Nontrivial (ReducedLp G p)) (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G) :
    Nonamenable G := by
  have h := (hasLpClass_iff hp).mpr hne
  obtain ⟨T,hT⟩ := h.local_detection (zero_lt_one.trans_le hp)
  have aux (H : Subgroup G) [Group.FG H] (hs : ∀ t ∈ T, t ∈ H)
      (hv : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic H) : Nonamenable G := by
    obtain ⟨U,hU⟩ := expand_fg hp h2 ((hasLpClass_iff hp).mp (hT H hs)) hv
    exact ⟨_,Burnside.coset_gap H U hU⟩
  rcases hp.eq_or_lt with heq | hlt
  · have hpt : p ≠ ⊤ := by rintro rfl; norm_num at hp
    have hp1 : p = 1 := (ENNReal.toReal_eq_toReal_iff' hpt ENNReal.one_ne_top).mp
      (by simpa using heq.symm)
    have hloc : ¬∀ K : Subgroup G, Group.FG K → Group.IsVirtuallyCyclic K := by
      intro hc
      have hh := locally_cyclic_zero hc (hn.resolve_left (by linarith))
      subst p
      exact not_subsingleton_iff_nontrivial.mpr hne hh
    push Not at hloc
    obtain ⟨K,hK,hvk⟩ := hloc
    obtain ⟨S,hS,hfin⟩ := (Subgroup.fg_iff K).mp ((Group.fg_iff_subgroup_fg K).mp hK)
    let H := Subgroup.closure ((T : Set G) ∪ S)
    have : Group.FG H := (Group.fg_iff_subgroup_fg _).mpr
      ((Subgroup.fg_iff _).mpr ⟨_,rfl,T.finite_toSet.union hfin⟩)
    have hle : K ≤ H := by rw [← hS]; exact Subgroup.closure_mono Set.subset_union_right
    refine aux H (fun t ht => Subgroup.subset_closure (.inl ht)) (.inr ?_)
    intro hv
    exact hvk (Group.IsVirtuallyCyclic.of_injective
      (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle))
  let H := Subgroup.closure (T : Set G)
  have : Group.FG H := (Group.fg_iff_subgroup_fg _).mpr
    ((Subgroup.fg_iff _).mpr ⟨_,rfl,T.finite_toSet⟩)
  exact aux H (fun t ht => Subgroup.subset_closure ht) (.inl hlt)

/-- Persistence of nonvanishing for every larger finite exponent. -/
theorem persistence_le_two [Fact (1 ≤ q)] (hp : 1 ≤ p.toReal) (h2 : p.toReal ≤ 2)
    (hne : Nontrivial (ReducedLp G p)) (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G)
    (hq : p.toReal < q.toReal) : Nontrivial (ReducedLp G q) := by
  obtain ⟨_,he⟩ := expansion_le_two hp h2 hne hn
  exact (hasLpClass_iff (hp.trans hq.le)).mp (((hasLpClass_iff hp).mpr hne).increase hp hq he)

theorem hilbert_of_le_two (hp : 1 ≤ p.toReal) (h2 : p.toReal ≤ 2)
    (hne : Nontrivial (ReducedLp G p)) (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G) :
    Nontrivial (Burnside.ReducedH1 (Burnside.regular G)) := by
  apply reduced_two_iff.mpr
  rcases h2.eq_or_lt with he | hl
  · have hpt : p ≠ ⊤ := by rintro rfl; norm_num at hp
    have hp2 : p = 2 := (ENNReal.toReal_eq_toReal_iff' hpt (by norm_num)).mp
      (by simpa using he)
    subst p
    exact hne
  exact persistence_le_two hp h2 hne hn (by simpa using hl)

end GroupBetti.MW
