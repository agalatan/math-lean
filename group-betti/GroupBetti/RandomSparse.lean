-- group-betti/GroupBetti/RandomSparse.lean
import GroupBetti.RandomBase

/-! # Uniform sparse arrays for orbit tests
For each row, use finite-alphabet avoidance to separate all differences
of distinct columns. An inner limit supplies arbitrarily long finite
conjugation orbits, with a prescribed size depending on the row.
A countable diagonal then enforces the two requirements simultaneously.
-/
noncomputable section
namespace GroupBetti.MW.VN
open Filter Finset Fourier
open scoped Classical
variable {G : Type*} [Group G] {I : Type}

private def expand (i j : I) (l : List (G × G)) : List (Letter G I) :=
  l.flatMap fun p => [(p.1,i,false),(1,j,true),(p.2,j,false),(1,i,true)]

private theorem evaluate (i j : I) (X : I → G) (l : List (G × G)) :
    ((expand i j l).map (part X)).prod =
      (l.map (fun p => p.1 * conj ((X i)⁻¹ * X j) p.2)).prod := by
  induction l with
  | nil => simp [expand]
  | cons p l ih =>
    simp only [expand,List.flatMap_cons,List.map_append,List.prod_append] at *
    rw [ih]
    simp [part, signed, conj, mul_assoc]

private theorem chain (i j : I) (h : G) (l : List (G × G)) (hij : i ≠ j) (hh : h ≠ 1)
    (hl : ∀ a ∈ l, a.1 ≠ 1 ∧ a.2 ≠ 1) :
    (expand i j ((1,h)::l)).IsChain Linked := by
  have aux (a : Letter G I) : (a :: (expand i j l)).IsChain Linked := by
    induction l generalizing a with
    | nil => simp [expand]
    | cons p l ih =>
      have hp := hl p (by simp)
      have hr := ih (fun q hq => hl q (by simp [hq])) (1,i,true)
      change List.IsChain Linked (a :: (p.1,i,false) :: (1,j,true) :: (p.2,j,false) ::
        (1,i,true) :: expand i j l)
      simp only [List.isChain_cons_cons]
      exact ⟨.inl hp.1,.inr (.inl hij),.inl hp.2,.inr (.inl hij.symm),hr⟩
  change List.IsChain Linked ((1,i,false) :: (1,j,true) :: (h,j,false) ::
    (1,i,true) :: expand i j l)
  simp only [List.isChain_cons_cons]
  exact ⟨.inr (.inl hij),.inl hh,.inr (.inl hij.symm),aux _⟩


private abbrev Stage (G : Type*) := Finset G × ℕ

private theorem rows (I : Type) [Fintype I]
    (ha : ∀ (I : Type) [Fintype I] (A : Finset G) (M : ℕ), ∃ X : I → G, Avoid X A M) :
    ∃ X : Stage G → I → G, ∀ i j : I, i ≠ j →
      Alternates (fun s => (X s i)⁻¹ * X s j) := by
  choose X hX using fun s : Stage G => ha I s.1 s.2
  refine ⟨X,?_⟩
  intro i j hij h l z hh hl
  let w := expand i j ((1,h)::l)
  filter_upwards [eventually_ge_atTop (insert z (w.toFinset.image Prod.fst),w.length)]
    with s hs
  have hw : read (X s) z w ≠ 1 :=
    hX s w z (by simp [w,expand]) hs.2 (chain i j h l hij hh hl)
      (fun a ha => hs.1 (mem_insert_of_mem (mem_image_of_mem Prod.fst
        (List.mem_toFinset.mpr ha)))) (hs.1 (mem_insert_self _ _))
  simpa only [read,w,evaluate,List.map_cons,List.prod_cons,one_mul] using hw

private abbrev Test (G : Type*) := (G × List (G × G) × G) ⊕ (G × G × G)

private def runs (n : ℕ) (u : G) : Test G → Prop
  | .inl (h,l,z) => h ≠ 1 → (∀ a ∈ l, a.1 ≠ 1 ∧ a.2 ≠ 1) →
      conj u h * (l.map (fun p => p.1 * conj u p.2)).prod * z ≠ 1
  | .inr (g,h,l) => g ≠ 1 → h ≠ 1 → l ≠ 1 → (h,l) ≠ (g,g) →
      Set.InjOn (Fourier.orbit (pair u g g) (pair u h l)) ↑(range (size n ^ 4))


private theorem run_one (n : ℕ) {u : Stage G → G}
    (hu : Alternates u) (hv : Alternates (fun s => (u s)⁻¹)) (t : Test G) :
    ∀ᶠ s in atTop, runs n (u s) t := by
  rcases t with ⟨h,l,z⟩|⟨g,h,l⟩
  · by_cases hw : h ≠ 1 ∧ ∀ a ∈ l, a.1 ≠ 1 ∧ a.2 ≠ 1
    · exact (hu h l z hw.1 hw.2).mono fun _ hs _ _ => hs
    exact Eventually.of_forall fun _ hh hl => (hw ⟨hh,hl⟩).elim
  · by_cases hw : g ≠ 1 ∧ h ≠ 1 ∧ l ≠ 1 ∧ (h,l) ≠ (g,g)
    · exact (orbit_injective hu hv hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 (size n ^ 4)).mono
        fun _ hs _ _ _ _ => hs
    exact Eventually.of_forall fun _ hg hh hl hne => (hw ⟨hg,hh,hl,hne⟩).elim

private theorem run_row (n : ℕ) (T : Finset (Test G))
    (ha : ∀ (I : Type) [Fintype I] (A : Finset G) (M : ℕ), ∃ X : I → G, Avoid X A M) :
    ∃ Y : Idx n → G, ∀ t ∈ T, ∀ i : Ed n, runs n ((Y i.val.1)⁻¹ * Y i.val.2) t := by
  obtain ⟨X,hX⟩ := rows (Idx n) ha
  have he : ∀ᶠ s in atTop, ∀ t ∈ T, ∀ i ∈ (univ : Finset (Ed n)),
      runs n ((X s i.val.1)⁻¹ * X s i.val.2) t := by
    refine (Finset.eventually_all _).mpr fun t _ => (Finset.eventually_all _).mpr fun i _ => ?_
    apply run_one n (hX _ _ i.property) _ t
    simpa only [mul_inv_rev,inv_inv] using hX _ _ i.property.symm
  obtain ⟨s,hs⟩ := he.exists
  exact ⟨X s,fun t ht i => hs t ht i (mem_univ _)⟩


theorem exists_sparse [Countable G]
    (ha : ∀ (I : Type) [Fintype I] (A : Finset G) (M : ℕ), ∃ X : I → G, Avoid X A M) :
    ∃ Y : ∀ n, Idx n → G, Sparse Y := by
  obtain ⟨f,hf⟩ := exists_surjective_nat (Test G)
  choose Y hY using fun n => run_row n ((range n).image f) ha
  have H (t : Test G) : ∀ᶠ n in atTop, ∀ i : Ed n, runs n (diffAt Y n i) t := by
    obtain ⟨j,rfl⟩ := hf t
    filter_upwards [eventually_ge_atTop (j+1)] with n hn
    exact hY n _ (mem_image.mpr ⟨j,mem_range.mpr hn,rfl⟩)
  have he (i : ∀ n, Ed n) : Alternates (fun n => diffAt Y n (i n)) := by
    intro h l z hh hl
    exact (H (.inl (h,l,z))).mono fun n hn => hn (i n) hh hl
  refine ⟨Y,fun i => ⟨he i,?_⟩,?_⟩
  · simpa only [diffAt,mul_inv_rev,inv_inv] using
      he (fun n => ⟨((i n).val.2,(i n).val.1),(i n).property.symm⟩)
  · intro g h l hg hh hl hne
    exact (H (.inr (g,h,l))).mono fun _ hn i => hn i hg hh hl hne

end GroupBetti.MW.VN
