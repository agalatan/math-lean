-- group-betti/GroupBetti/ConjEnlarge.lean
import GroupBetti.BoundedExponent
import GroupBetti.FCDescent

/-! Exceptional sets for conjugation expansion without finite generation. -/
namespace GroupBetti.Burnside

open Finset MW.FC
variable {G : Type*} [Group G] [DecidableEq G] {S K : Finset G}

/-- A finite conjugacy class must meet the exceptional set. -/
theorem finite_orbit_meets (h : ConjExpands S (fun x => x ∉ K))
    {x : G} (hx : (orbit x).Finite) : ∃ y ∈ K, y ∈ orbit x := by
  obtain ⟨δ, hd, he⟩ := h
  by_contra! hdis
  let A := hx.toFinset
  have ha : 0 < (A.card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨x, hx.mem_toFinset.mpr (mem_orbit x)⟩)
  have hc : conjSet S A ⊆ A := by
    intro y hy
    obtain ⟨s, _, hy⟩ := mem_biUnion.mp hy
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hy
    exact hx.mem_toFinset.mpr (conj_orbit (hx.mem_toFinset.mp ht) s)
  have hle := (he A (fun y hy hk => hdis y hk (hx.mem_toFinset.mp hy))).trans
    (Nat.cast_le.mpr (card_le_card hc))
  linarith [mul_pos hd ha]

/-- Every FC element belongs to one of finitely many finite conjugacy classes. -/
theorem fc_finite_of_off (h : ConjExpands S (fun x => x ∉ K)) :
    (centre G : Set G).Finite := by
  let E := (K : Set G) ∩ (centre G : Set G)
  have hE : E.Finite := (finite_toSet K).subset Set.inter_subset_left
  refine (hE.biUnion (t := orbit) (fun _ hy => hy.2)).subset ?_
  intro x hx
  obtain ⟨y, hy, ⟨s, rfl⟩⟩ := finite_orbit_meets h (x := x) hx
  refine Set.mem_iUnion.mpr ⟨s*x*s⁻¹, Set.mem_iUnion.mpr ⟨⟨hy, ?_⟩, ?_⟩⟩
  · exact Subgroup.Normal.conj_mem x hx s
  · exact ⟨s⁻¹, by group⟩

private theorem many_conjugates (N : ℕ) (k : G) :
    ∃ U : Finset G, (orbit k).Infinite → N ≤ (conjSet U {k}).card := by
  by_cases hk : (orbit k).Infinite
  · obtain ⟨A, ha, hc⟩ := hk.exists_subset_card_eq N
    let f : G → G := fun s => s*k*s⁻¹
    let u := Function.invFun f
    refine ⟨A.image u, fun _ => hc ▸ ?_⟩
    refine card_le_card ?_
    intro x hx
    refine mem_biUnion.mpr ⟨u x, mem_image_of_mem u hx, ?_⟩
    exact mem_image.mpr ⟨k, mem_singleton_self _, Function.invFun_eq (ha hx)⟩
  · exact ⟨∅, fun hi => (hk hi).elim⟩

private theorem conj_subset_of_subsets {T A B : Finset G} (h : S ⊆ T) (h' : A ⊆ B) :
    conjSet S A ⊆ conjSet T B := by
  intro x hx
  obtain ⟨s, hs, hmem⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨s, h hs, image_mono _ h' hmem⟩

/-- Adding finitely many conjugators at the exceptional points suffices for
expansion on every infinite conjugacy class, without generation assumptions. -/
theorem conj_enlarge (h1 : (1 : G) ∈ S) (h : ConjExpands S (fun x => x ∉ K)) :
    ∃ T : Finset G, S ⊆ T ∧
      ConjExpands T (fun x => (Set.range fun s : G => s*x*s⁻¹).Infinite) := by
  obtain ⟨δ, hd, he⟩ := h
  obtain ⟨N, hN⟩ := exists_nat_gt (2*(1+δ)*(K.card : ℝ)/δ)
  choose U hu using many_conjugates (G := G) N
  let T := S ∪ K.biUnion U
  have hsub : S ⊆ T := subset_union_left
  refine ⟨T, hsub, δ/(2+δ), by positivity, ?_⟩
  intro A hA
  have hmono : conjSet S (A \ K) ⊆ conjSet T A :=
    conj_subset_of_subsets hsub sdiff_subset
  have hle := (he _ fun _ hx => (mem_sdiff.mp hx).2).trans (Nat.cast_le.mpr (card_le_card hmono))
  have hbound : 2*(1+δ)*(A.card : ℝ) ≤ (2+δ)*((conjSet T A).card : ℝ) := by
    by_cases hk : ∃ k ∈ A, k ∈ K
    · obtain ⟨k, hka, hkk⟩ := hk
      have hU : U k ⊆ T := fun _ hx => mem_union_right S (mem_biUnion.mpr ⟨k, hkk, hx⟩)
      have hbig := (hu k (hA k hka)).trans
        (card_le_card (conj_subset_of_subsets hU (singleton_subset_iff.mpr hka)))
      have hl := (div_lt_iff₀ hd).mp (hN.trans_le (Nat.cast_le.mpr hbig))
      have hc : (A.card : ℝ) ≤ ((A \ K).card : ℝ) + (K.card : ℝ) := by
        exact_mod_cast (show A.card ≤ (A \ K).card + K.card from card_le_card_sdiff_add_card)
      linarith only [hle, hl, mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 1+δ)]
    · push Not at hk
      have hb := (he A hk).trans
        (Nat.cast_le.mpr (card_le_card (conj_subset_of_subsets hsub (Subset.refl A))))
      have hs : A ⊆ conjSet T A := fun x hx =>
        mem_biUnion.mpr ⟨1, hsub h1, mem_image.mpr ⟨x, hx, by simp⟩⟩
      have hδ : 0 ≤ δ*((conjSet T A).card : ℝ) :=
        mul_nonneg hd.le ((Nat.cast_nonneg _).trans (Nat.cast_le.mpr (card_le_card hs)))
      linarith only [hb, hδ]
  rw [add_mul, one_mul, div_mul_eq_mul_div, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  linarith only [hbound]

end GroupBetti.Burnside
