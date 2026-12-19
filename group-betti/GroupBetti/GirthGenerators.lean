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

/-- No generator selection or dictionary is supplied. They are chosen once
for the whole family of endpoints and for every requested girth. -/
theorem uniform_coprime_girth [Infinite H] (π : G →* H) (hπ : Function.Surjective π)
    {l q : ℕ} (s : Fin l → G) (hg : Subgroup.closure (Set.range s) = ⊤)
    (hq : l < q) (hc : ∀ Y : G, Nat.Coprime q (orderOf Y)) :
    ∃ (t : Fin l → G) (A : Finset H), A.card ≤ (l+1)*(l+1) ∧ (1 : H) ∈ A ∧
      Subgroup.closure (Set.range t) = ⊤ ∧
      ∀ Y : G, Subgroup.closure (Set.range (shifted t Y q)) = ⊤ ∧
        ∀ D, SingleAvoid (π Y) (A : Set H) (q*D) → GirthGT (shifted t Y q) D := by
  obtain ⟨t,ht,ht1,ht2⟩ := choose_generators π hπ s hg
  obtain ⟨A,hA,hsize⟩ := dictionary_size (π ∘ t)
  refine ⟨t,A,hsize,?_,ht,fun Y => ⟨shifted_generates ht Y (hc Y),?_⟩⟩
  · change (1 : H) ∈ (A : Set H)
    rw [hA]
    exact Or.inl rfl
  · intro D ha
    rw [hA] at ha
    exact (coprime_girth π t ht ht1 ht2 hq Y (hc Y) D ha).2

/-- All orders supported on a fixed finite set of primes suffice. One may
take M to be the product of those primes, with an element-dependent exponent. -/
theorem smooth_orders {M : ℕ} (hM : 0 < M) (l : ℕ)
    (ht : ∀ Y : G, ∃ n : ℕ, Y ^ (M ^ n : ℕ) = 1) :
    ∃ q : ℕ, l < q ∧ ∀ Y : G, Nat.Coprime q (orderOf Y) := by
  have hl := Nat.le_mul_of_pos_right l hM
  refine ⟨1 + l * M, by omega, ?_⟩
  intro Y
  obtain ⟨n,hn⟩ := ht Y
  have hc : Nat.Coprime (1 + l * M) M :=
    (Nat.coprime_add_mul_right_left _ _ _).mpr (Nat.coprime_one_left _)
  exact Nat.Coprime.of_dvd_right (orderOf_dvd_iff_pow_eq_one.mpr hn) (hc.pow_right n)

/-- A finite rank l+1 generating tuple with arbitrary girth in any smooth
torsion group admitting an infinite quotient with simultaneous avoidance.
The radius of the shifted tuple is bounded separately in shifted_radius. -/
theorem unbounded_girth [Infinite H] (π : G →* H) (hπ : Function.Surjective π)
    {l M : ℕ} (hM : 0 < M) (s : Fin l → G) (hg : Subgroup.closure (Set.range s) = ⊤)
    (ht : ∀ Y : G, ∃ n : ℕ, Y ^ (M ^ n : ℕ) = 1)
    (ha : ∀ (A : Finset H) (_ : (1 : H) ∈ A) (N : ℕ), ∃ x, SingleAvoid x (A : Set H) N) :
    ∀ D : ℕ, ∃ t : Option (Fin l) → G, Subgroup.closure (Set.range t) = ⊤ ∧ GirthGT t D := by
  obtain ⟨q,hq,hc⟩ := smooth_orders hM l ht
  obtain ⟨t,A,_,hA,_,hu⟩ := uniform_coprime_girth π hπ s hg hq hc
  intro D
  obtain ⟨x,hx⟩ := ha A hA (q*D)
  obtain ⟨Y,rfl⟩ := hπ x
  exact ⟨shifted t Y q, (hu Y).1, (hu Y).2 D hx⟩

/-- For torsion 5-groups one fixed choice of generators a,b has the required
property for every Y. The dictionary contains at most nine coefficients. -/
theorem torsion5_uniform [Infinite H] (π : G →* H) (hπ : Function.Surjective π)
    (s : Fin 2 → G) (hg : Subgroup.closure (Set.range s) = ⊤)
    (ht : ∀ Y : G, ∃ n : ℕ, Y ^ (5 ^ n : ℕ) = 1) :
    ∃ (a b : G) (A : Finset H), A.card ≤ 9 ∧ (1 : H) ∈ A ∧
      Subgroup.closure ({a,b} : Set G) = ⊤ ∧
      ∀ Y : G, Subgroup.closure ({Y^3, a*Y, b*Y^2} : Set G) = ⊤ ∧
        ∀ D, SingleAvoid (π Y) (A : Set H) (3*D) → GirthGT (triple a b Y) D := by
  have hc (Y : G) : Nat.Coprime 3 (orderOf Y) := by
    obtain ⟨n,hn⟩ := ht Y
    exact Nat.Coprime.of_dvd_right (orderOf_dvd_iff_pow_eq_one.mpr hn)
        ((show Nat.Coprime 3 5 from by decide).pow_right n)
  obtain ⟨t,A,hsize,hA,ht',hu⟩ := uniform_coprime_girth π hπ s hg (by decide : 2 < 3) hc
  have he : pair (t 0) (t 1) = t := by
    funext j
    apply (show ∀ i, pair (t 0) (t 1) i = t i by simp [Fin.forall_fin_two, pair])
  refine ⟨t 0,t 1,A,hsize,hA,?_,?_⟩
  · rw [← pair_range,he]
    exact ht'
  · intro Y
    rw [← triple_range]
    unfold triple
    rw [he]
    exact hu Y


end GroupBetti.MW.Girth
