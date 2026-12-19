-- group-betti/GroupBetti/RandomSparse.lean
import GroupBetti.RandomBase

/-! # Sparse arrays inside a normal subgroup

A row consists of distinct elements of the acting subgroup conjugated by
a single group element. Each difference is the conjugate of a nonidentity
element, so one-variable avoidance suffices for all the tests in a row.
The diagonal argument makes the estimates uniform over all differences.
-/
noncomputable section
namespace GroupBetti.MW.VN
open Filter Finset Fourier
open scoped Classical
variable {G : Type*} [Group G]

private abbrev Stage (G : Type*) := Finset G × ℕ

private theorem rows (n : ℕ) {K : Subgroup G} [K.Normal] (hi : (K : Set G).Infinite)
    {t : Stage G → G} (ht : Separates t) :
    ∃ X : Stage G → Idx n → G, (∀ s i, X s i ∈ K) ∧
      ∀ i j : Idx n, i ≠ j → Alternates (fun s => (X s i)⁻¹ * X s j) := by
  let f : Idx n ↪ (K : Set G) := Fin.valEmbedding.trans (hi.natEmbedding _)
  refine ⟨fun s i => conj (t s) (f i).val,
    fun s i => Subgroup.Normal.conj_mem _ (f i).property _, ?_⟩
  intro i j hij
  have hn : (f i).val⁻¹ * (f j).val ≠ 1 :=
    fun h => hij (f.injective (Subtype.ext (inv_mul_eq_one.mp h)))
  simpa [conj,mul_assoc] using ht.alternates hn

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
    {K : Subgroup G} [K.Normal] (hi : (K : Set G).Infinite)
    {t : Stage G → G} (ht : Separates t) :
    ∃ Y : Idx n → G, (∀ i, Y i ∈ K) ∧
      ∀ w ∈ T, ∀ i : Ed n, runs n ((Y i.val.1)⁻¹ * Y i.val.2) w := by
  obtain ⟨X,hK,hX⟩ := rows n hi ht
  have he : ∀ᶠ s in atTop, ∀ t ∈ T, ∀ i ∈ (univ : Finset (Ed n)),
      runs n ((X s i.val.1)⁻¹ * X s i.val.2) t := by
    refine (Finset.eventually_all _).mpr fun t _ => (Finset.eventually_all _).mpr fun i _ => ?_
    apply run_one n (hX _ _ i.property) _ t
    simpa only [mul_inv_rev,inv_inv] using hX _ _ i.property.symm
  obtain ⟨s,hs⟩ := he.exists
  exact ⟨X s,hK s,fun t ht i => hs t ht i (mem_univ _)⟩

theorem exists_sparse [Countable G] {K : Subgroup G} [K.Normal]
    (hk : K ≠ ⊥) (hicc : ∀ g : G, g ≠ 1 → (FC.orbit g).Infinite)
    (ha : ∀ (I : Type) [Fintype I] (A : Finset G) (M : ℕ), ∃ X : I → G, Avoid X A M) :
    ∃ Y : ∀ n, Idx n → G, Sparse Y ∧ ∀ n i, Y n i ∈ K := by
  obtain ⟨k,hk'⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hk
  have hi : (K : Set G).Infinite := by
    refine (hicc k (fun h => hk' (Subtype.ext h))).mono ?_
    rintro _ ⟨g,rfl⟩
    exact Subgroup.Normal.conj_mem _ k.property g
  obtain ⟨t,ht⟩ := Fourier.net (G:=G) (fun A _ M => ha Unit A M)
  obtain ⟨f,hf⟩ := exists_surjective_nat (Test G)
  choose Y hK hY using fun n => run_row n ((range n).image f) hi ht
  have H (t : Test G) : ∀ᶠ n in atTop, ∀ i : Ed n, runs n (diffAt Y n i) t := by
    obtain ⟨j,rfl⟩ := hf t
    filter_upwards [eventually_ge_atTop (j+1)] with n hn
    exact hY n _ (mem_image.mpr ⟨j,mem_range.mpr hn,rfl⟩)
  have he (i : ∀ n, Ed n) : Alternates (fun n => diffAt Y n (i n)) := by
    intro h l z hh hl
    exact (H (.inl (h,l,z))).mono fun n hn => hn (i n) hh hl
  refine ⟨Y,⟨fun i => ⟨he i,?_⟩,?_⟩,hK⟩
  · simpa only [diffAt,mul_inv_rev,inv_inv] using
      he (fun n => ⟨((i n).val.2,(i n).val.1),(i n).property.symm⟩)
  · intro g h l hg hh hl hne
    exact (H (.inr (g,h,l))).mono fun _ hn i => hn i hg hh hl hne

end GroupBetti.MW.VN
