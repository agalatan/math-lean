-- group-betti/GroupBetti/LocalGap.lean
import GroupBetti.LocalGapBase
import GroupBetti.Coset
import GroupBetti.ConjEnlarge

/-! # Finite detection of reduced cohomology and conjugation expansion

No finite generation or countability assumption is needed on the ambient
group. A single finite test set works for all larger symmetric finite sets.
-/

namespace GroupBetti.Burnside
open Filter Finset
open scoped lp Topology

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset G} {π : Rep G E} {b : G → E}

/-- The quotient definition implies the finite approximation definition. -/
theorem almostInner_of_class_zero (hb : Cocycle π b)
    (hz : (Submodule.Quotient.mk (⟨b,hb⟩ : cocycles π) : ReducedH1 π) = 0) :
    AlmostInner π b := by
  let c : cocycles π := ⟨b,hb⟩
  have hc : c ∈ closure (LinearMap.range (coboundary π) : Set (cocycles π)) :=
    (Submodule.Quotient.mk_eq_zero _).mp hz
  intro T ε hε
  have hf : ∀ᶠ u in 𝓝 c, ∀ t ∈ T, ‖b t - u.val t‖ < ε := by
    refine (Finset.eventually_all T).mpr ?_
    intro t _
    have ht : Continuous (fun u : cocycles π => u.val t) :=
      (continuous_apply t).comp continuous_subtype_val
    apply ((tendsto_const_nhds (x:=b t)).sub (ht.tendsto c)).norm.eventually_lt_const
    change ‖b t - b t‖ < ε
    simpa
  obtain ⟨u,⟨v,rfl⟩,hu⟩ := ((mem_closure_iff_frequently.mp hc).and_eventually hf).exists
  exact ⟨v,hu⟩

theorem harmonic_reduced_nontrivial (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hb : Cocycle π b) (hh : ∑ s ∈ S, b s = 0) (hne : ∃ g, b g ≠ 0) :
    Nontrivial (ReducedH1 π) := by
  refine ⟨(Submodule.Quotient.mk (⟨b,hb⟩ : cocycles π) : ReducedH1 π),0,fun h => ?_⟩
  obtain ⟨g,hg⟩ := hne
  exact hg (harmonic_almostInner_zero S hsym hgen hb hh (almostInner_of_class_zero hb h) g)

theorem reduced_test (hne : Nontrivial (ReducedH1 π)) :
    ∃ b : G → E, Cocycle π b ∧ ∃ T : Finset G, Test T π b := by
  have hn : ¬ ∀ b, Cocycle π b → AlmostInner π b := by
    intro h
    obtain ⟨x,y,hxy⟩ := hne
    exact hxy ((reducedH1_zero h).elim _ _)
  unfold AlmostInner at hn
  push Not at hn
  obtain ⟨b,hb,T,hT⟩ := hn
  exact ⟨b,hb,T,hT⟩

variable [DecidableEq G] [CompleteSpace E]

/-- Every symmetric finite set witnessing nonvanishing yields a nonzero
harmonic regular cocycle on the subgroup it generates. -/
theorem local_gap (S : Finset G) (h1 : 1 ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    {b : G → ℓ²(G,E)} (hb : Cocycle (leftRegular G E) b)
    (ht : Test S (leftRegular G E) b) :
    Expands S ∧ (∃ K : Finset G, ConjExpands S (fun x => x ∉ K)) ∧
    ∃ c : generated S → ℓ²(generated S,E), Cocycle (leftRegular (generated S) E) c ∧
      (∑ t ∈ inside S, c t = 0) ∧ ∃ t, c t ≠ 0 := by
  obtain ⟨c,hc,hh,hne⟩ := coset_harmonic (generated S) (inside S)
    (inside_sym hsym) (inside_gen S) (restrict_cocycle S hb) ht.local_ne
  have he : Expands (inside S) := by
    by_contra hn
    obtain ⟨g,hg⟩ := hne
    exact hg (folner_leftRegular (inside S) (mem_inside.mpr h1)
      (inside_sym hsym) (inside_gen S) hn c hc hh g)
  have he' := coset_gap _ _ he
  rw [inside_image] at he'
  obtain ⟨d,hd,hz,hD⟩ := ht.harmonic h1 hsym he' hb
  exact ⟨he',local_conj_off h1 hsym he' hd hz hD,c,hc,hh,hne⟩

open MW.FC

/-- The ambient finite-conjugacy subgroup restricts exactly to any
subgroup containing the conjugation expanders. -/
theorem local_fc (h : ConjExpands S (fun x => (orbit x).Infinite))
    {H : Subgroup G} (hS : ∀ s ∈ S, s ∈ H) (x : H) :
    x ∈ centre H ↔ (x:G) ∈ centre G := by
  constructor
  · intro hx
    by_contra hn
    obtain ⟨δ,hd,he⟩ := h
    have hf : (H.subtype '' orbit x).Finite := Set.Finite.image _ hx
    let A := hf.toFinset
    have hp : (0:ℝ) < A.card :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨x,hf.mem_toFinset.mpr ⟨x,mem_orbit x,rfl⟩⟩)
    have hc : conjSet S A ⊆ A := by
      intro y hy
      obtain ⟨s,hs,z,hz,rfl⟩ := mem_conjSet.mp hy
      obtain ⟨w,hw,rfl⟩ := hf.mem_toFinset.mp hz
      exact hf.mem_toFinset.mpr ⟨_,conj_orbit hw ⟨s,hS s hs⟩,rfl⟩
    have ha (y) (hy : y ∈ A) : (orbit y).Infinite := by
      obtain ⟨w,⟨t,rfl⟩,rfl⟩ := hf.mem_toFinset.mp hy
      apply Set.Infinite.mono _ (show (orbit (x:G)).Infinite from hn)
      have hm : (x:G) ∈ orbit (H.subtype (t*x*t⁻¹)) := by
        exact ⟨(t:G)⁻¹, by simp [mul_assoc]⟩
      rintro _ ⟨g,rfl⟩
      exact conj_orbit hm g
    have hb := (he A ha).trans (Nat.cast_le.mpr (card_le_card hc))
    linarith [mul_pos hd hp]
  · intro hx
    apply Set.Finite.of_finite_image (f:=H.subtype) _ H.subtype_injective.injOn
    apply (show (orbit (x:G)).Finite from hx).subset
    rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
    exact ⟨g,rfl⟩

/-- Symmetric finite enlargement, with the identity included. -/
theorem symmetric_superset (S : Finset G) :
    ∃ T : Finset G, S ⊆ T ∧ 1 ∈ T ∧ ∀ t ∈ T, t⁻¹ ∈ T := by
  refine ⟨insert 1 (S ∪ S.image Inv.inv),fun x hx =>
    mem_insert_of_mem (mem_union_left _ hx),mem_insert_self _ _,?_⟩
  intro t ht
  simp only [mem_insert,mem_union,mem_image] at ht ⊢
  rcases ht with rfl | h | ⟨s,hs,rfl⟩
  · simp
  · exact Or.inr (Or.inr ⟨t,h,rfl⟩)
  · exact Or.inr (Or.inl (by simpa))

/-- The same finite set works for all larger symmetric finite subsets.
One can therefore include the FC-centre and any desired coefficients. -/
theorem global_gap (hne : Nontrivial (ReducedH1 (leftRegular G E))) :
    (centre G : Set G).Finite ∧ ∃ S : Finset G, 1 ∈ S ∧ (∀ x ∈ centre G, x ∈ S) ∧
      ConjExpands S (fun x => (orbit x).Infinite) ∧
      ∀ T : Finset G, S ⊆ T → (∀ t ∈ T, t⁻¹ ∈ T) →
        Expands T ∧ (∀ x : generated T, x ∈ centre (generated T) ↔ (x:G) ∈ centre G) ∧
        Nontrivial (ReducedH1 (leftRegular (generated T) E)) ∧
        ∃ c : generated T → ℓ²(generated T,E), Cocycle (leftRegular (generated T) E) c ∧
          (∑ t ∈ inside T, c t = 0) ∧ ∃ t, c t ≠ 0 := by
  obtain ⟨b,hb,A,hA⟩ := reduced_test hne
  obtain ⟨B,hAB,h1,hsym⟩ := symmetric_superset A
  obtain ⟨_,⟨K,hK⟩,_⟩ := local_gap B h1 hsym hb (hA.mono hAB)
  have hf := fc_finite_of_off hK
  obtain ⟨U,hBU,hU⟩ := conj_enlarge h1 hK
  let S := U ∪ hf.toFinset
  have hUS : U ⊆ S := subset_union_left
  have hBS := hBU.trans hUS
  have hs : ConjExpands S (fun x => (orbit x).Infinite) := by
    obtain ⟨δ,hd,he⟩ := hU
    refine ⟨δ,hd,fun A h => (he A h).trans (Nat.cast_le.mpr (card_le_card ?_))⟩
    intro x hx
    obtain ⟨u,hu,y,hy,rfl⟩ := mem_conjSet.mp hx
    exact mem_conjSet.mpr ⟨u,hUS hu,y,hy,rfl⟩
  refine ⟨hf,S,hBS h1,fun x hx => mem_union_right _ (hf.mem_toFinset.mpr hx),
    hs,fun T hST ht => ?_⟩
  have hBT := hBS.trans hST
  obtain ⟨he,_,c,hc,hh,hc'⟩ := local_gap T (hBT h1) ht hb (hA.mono (hAB.trans hBT))
  exact ⟨he,local_fc hs (H:=generated T) (fun _ hx => Subgroup.subset_closure (hST hx)),
    harmonic_reduced_nontrivial (inside_sym ht) (inside_gen T) hc hh hc',c,hc,hh,hc'⟩

end GroupBetti.Burnside
