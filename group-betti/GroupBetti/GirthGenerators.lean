-- group-betti/GroupBetti/GirthGenerators.lean
import GroupBetti.Girth

/-!
# Choosing a generating tuple in an infinite quotient
A repeated or trivial projected generator can be multiplied by a word in the
others so as to give it a fresh nonidentity image. The size of the tuple is
unchanged. This is the generator selection argument of Proposition 11.
-/

namespace GroupBetti.MW.Girth
variable {G H ι : Type*} [Group G] [Group H]

private theorem fresh [Finite ι] [Infinite H] (π : G →* H) (hπ : Function.Surjective π)
    (s : ι → G) (hg : Subgroup.closure (Set.range s) = ⊤) (i : ι) :
    ∃ t : ι → G, Subgroup.closure (Set.range t) = ⊤ ∧ π (t i) ≠ 1 ∧
      ∀ j, j ≠ i → t j = s j ∧ π (t j) ≠ π (t i) := by
  classical
  by_cases good : π (s i) ≠ 1 ∧ ∀ j, j ≠ i → π (s j) ≠ π (s i)
  · exact ⟨s,hg,good.1,fun j hj => ⟨rfl,good.2 j hj⟩⟩
  let K := Subgroup.closure (s '' {j | j ≠ i})
  have hs : ∀ j, j ≠ i → s j ∈ K :=
    fun j hj => Subgroup.subset_closure ⟨j,hj,rfl⟩
  have hp : π (s i) ∈ K.map π := by
    by_contra ht
    apply good
    refine ⟨?_, ?_⟩
    · intro he
      apply ht
      rw [he]
      exact (K.map π).one_mem
    · intro j hj he
      exact ht (Subgroup.mem_map.mpr ⟨s j,hs j hj,he⟩)
  have hfull : K.map π = ⊤ := by
    apply top_unique
    calc
      ⊤ = Subgroup.map π ⊤ := by rw [Subgroup.map_top, MonoidHom.range_eq_top.mpr hπ]
      _ = Subgroup.map π (Subgroup.closure (Set.range s)) := by rw [hg]
      _ ≤ K.map π := by
        apply Subgroup.map_le_iff_le_comap.mpr
        apply (Subgroup.closure_le _).mpr
        rintro _ ⟨j,rfl⟩
        apply Subgroup.mem_comap.mpr
        by_cases hij : j = i
        · exact hij.symm ▸ hp
        · exact Subgroup.mem_map.mpr ⟨s j,hs j hij,rfl⟩
  obtain ⟨x,hx⟩ := ((Set.finite_range (π ∘ s)).insert (1 : H)).exists_notMem
  obtain ⟨v,hv,hev⟩ := Subgroup.mem_map.mp
    (show (π (s i))⁻¹ * x ∈ K.map π by rw [hfull]; exact Subgroup.mem_top _)
  let t := Function.update s i (s i * v)
  have hti : t i = s i * v := Function.update_self _ _ _
  have htj (j) (hj : j ≠ i) : t j = s j := Function.update_of_ne hj _ _
  have htiπ : π (t i) = x := by rw [hti,map_mul,hev,mul_inv_cancel_left]
  refine ⟨t,?_,?_,?_⟩
  · let J := Subgroup.closure (Set.range t)
    have hsub : K ≤ J := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨j,hj,rfl⟩
      exact Subgroup.subset_closure ⟨j,htj j hj⟩
    apply top_unique
    rw [← hg,Subgroup.closure_le]
    rintro _ ⟨j,rfl⟩
    change s j ∈ J
    by_cases hij : j = i
    · subst j
      have ha : t i ∈ J := Subgroup.subset_closure ⟨i,rfl⟩
      have hz := J.mul_mem ha (J.inv_mem (hsub hv))
      rwa [hti,mul_inv_cancel_right] at hz
    · exact hsub (hs j hij)
  · rw [htiπ]
    exact fun he => hx (Set.mem_insert_iff.mpr (Or.inl he))
  · intro j hj
    refine ⟨htj j hj,?_⟩
    rw [htj j hj,htiπ]
    exact fun he => hx (Set.mem_insert_iff.mpr (Or.inr ⟨j,he⟩))

theorem choose_generators [Finite ι] [Infinite H] (π : G →* H) (hπ : Function.Surjective π)
    (s : ι → G) (hg : Subgroup.closure (Set.range s) = ⊤) :
    ∃ t : ι → G, Subgroup.closure (Set.range t) = ⊤ ∧
      (∀ i, (π ∘ t) i ≠ 1) ∧ Function.Injective (π ∘ t) := by
  classical
  let _ := Fintype.ofFinite ι
  have choose (S : Finset ι) :
      ∃ t : ι → G, Subgroup.closure (Set.range t) = ⊤ ∧
        ∀ i ∈ S, π (t i) ≠ 1 ∧ ∀ j, j ≠ i → π (t j) ≠ π (t i) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨s,hg,by simp⟩
    | @insert i S hnot ih =>
      obtain ⟨u,hu,hu'⟩ := ih
      obtain ⟨t,ht,hi,hrest⟩ := fresh π hπ u hu i
      refine ⟨t,ht,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact ⟨hi,fun k hk => (hrest k hk).2⟩
      · have hji : j ≠ i := fun e => hnot (e ▸ hj')
        refine ⟨by rw [(hrest j hji).1]; exact (hu' j hj').1,?_⟩
        intro k hk
        by_cases hki : k = i
        · subst k
          exact (hrest j hji).2.symm
        · rw [(hrest j hji).1,(hrest k hki).1]
          exact (hu' j hj').2 k hk
  obtain ⟨t,ht,hu⟩ := choose Finset.univ
  refine ⟨t,ht,fun i => (hu i (Finset.mem_univ _)).1,?_⟩
  intro i j he
  exact by_contra fun hne => (hu j (Finset.mem_univ _)).2 i hne he

end GroupBetti.MW.Girth
