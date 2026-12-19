-- codex-2f29. After one zero, centrality of its neighbor is enough.
import InnerZeros
import InnerEscape

namespace Burnside5.Burnside.InnerMatches
open Subgroup Residual
variable {G : Type*} [Group G]

theorem map_inner {F : Type*} [Group F] (f : G →* F) (m n : G) (i : ℕ) :
    f (inner m n i) = inner (f m) (f n) i := by
  simp only [inner,cm,cj,q,map_mul,map_inv,map_pow]

/-- The two consecutive values can both lie in the locally finite radical. -/
theorem consecutive_local (five : Five G) {m n : G} (gen : closure ({m,n} : Set G) = ⊤)
    (j : ℕ) (u : inner m n j ∈ LF.radical G)
    (v : inner m n (j+1) ∈ LF.radical G) : Finite G := by
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  let L := LF.radical G
  let f := QuotientGroup.mk' L
  have sur : Function.Surjective f := QuotientGroup.mk'_surjective L
  have fin := consecutive_zeros (five_of_surjective five f sur) (f m) (f n) j
    (by rw [← map_inner]; exact (QuotientGroup.eq_one_iff _).mpr u)
    (by rw [← map_inner]; exact (QuotientGroup.eq_one_iff _).mpr v)
  rw [generated_of_surjective gen f sur] at fin
  exact LF.finite_of_quotient (Finite.of_surjective (⊤ : Subgroup (G ⧸ L)).subtype
    (fun z => ⟨⟨z,mem_top z⟩,rfl⟩))

private theorem central (five : Five G) {m n : G} (gen : closure ({m,n} : Set G) = ⊤)
    (j : ℕ) (first : inner m n j = 1)
    (l : cm (inner m n (j+1)) m = 1) (r : cm (inner m n (j+1)) n = 1) : Finite G := by
  apply consecutive_local five gen j (by rw [first]; exact one_mem _)
  let y := inner m n (j+1)
  have le : closure ({m,n} : Set G) ≤ centralizer ({y} : Set G) := by
    exact (closure_le _).mpr (Set.pair_subset_iff.mpr
      ⟨mem_centralizer_singleton_iff.mpr (Triangle.cm_one_iff.mp l).symm,
       mem_centralizer_singleton_iff.mpr (Triangle.cm_one_iff.mp r).symm⟩)
  rw [gen] at le
  have : (centralizer ({y} : Set G)).FiniteIndex := finiteIndex_of_le le
  obtain ⟨N,_,_,hm⟩ := FC.in_finite_normal five y
  exact LF.le_radical (H := N) (LF.local_of_finite _) hm

/-- Kill the two commutators of the neighboring word, leaving the word itself free. -/
theorem central_quotient (five : Five G) {m n : G} (gen : closure ({m,n} : Set G) = ⊤)
    (j : ℕ) (first : inner m n j = 1) :
    let y := inner m n (j+1)
    Finite (G ⧸ normalClosure ({cm y m,cm y n} : Set G)) := by
  let y := inner m n (j+1)
  let L := normalClosure ({cm y m,cm y n} : Set G)
  let f := QuotientGroup.mk' L
  have sur : Function.Surjective f := QuotientGroup.mk'_surjective L
  have eq (z : G) (h : cm y z ∈ L) : cm (inner (f m) (f n) (j+1)) (f z) = 1 := by
    have e : f (cm y z) = 1 := (QuotientGroup.eq_one_iff _).mpr h
    rw [← map_inner]
    simpa only [y,cm,cj,map_inv,map_mul] using e
  exact central (five_of_surjective five f sur) (generated_of_surjective gen f sur) j
    (by rw [← map_inner,first,map_one])
    (eq _ (subset_normalClosure (by simp))) (eq _ (subset_normalClosure (by simp)))

/-- If the neighbor is central in all finite images, its two commutators
normally generate the finite residual even under internal conjugation. -/
theorem central_internal (five : Five G) {m n : G} (gen : closure ({m,n} : Set G) = ⊤)
    (j : ℕ) (first : inner m n j = 1)
    (l : cm (inner m n (j+1)) m ∈ K G) (r : cm (inner m n (j+1)) n ∈ K G) :
    let y := inner m n (j+1)
    normalClosure ({cm y m,cm y n} : Set G) = K G ∧
    normalClosure ({⟨cm y m,l⟩,⟨cm y n,r⟩} : Set (K G)) = ⊤ := by
  let y := inner m n (j+1)
  let L := normalClosure ({cm y m,cm y n} : Set G)
  have fin : Finite (G ⧸ L) := central_quotient five gen j first
  have : L.FiniteIndex := finiteIndex_iff_finite_quotient.mpr fin
  have le : L ≤ K G := normalClosure_le_normal (Set.pair_subset_iff.mpr ⟨l,r⟩)
  have : (K G).FiniteIndex := finiteIndex_of_le le
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  refine ⟨le_antisymm le (K_le _), (JI.ambient_iff_internal five _).mp ?_⟩
  rw [Set.image_pair]
  exact fin

#print axioms map_inner
#print axioms consecutive_local
#print axioms central_quotient
#print axioms central_internal
end Burnside5.Burnside.InnerMatches
