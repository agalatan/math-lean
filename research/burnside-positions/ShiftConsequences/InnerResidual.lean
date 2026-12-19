-- codex-2f29. What is left after imposing a single inner match.
import InnerFC

namespace Burnside5.Burnside.InnerMatches
open Subgroup Residual
variable {G : Type*} [Group G]

/-- With one match imposed, killing any other match of the same spacing gives
a finite quotient. No membership in the finite residual is needed. -/
theorem one_more (five : Five G) {m n : G} (gen : closure ({m,n} : Set G) = ⊤)
    (j k h : ℕ) (hk : k % 5 ≠ 0) (hh : h % 5 ≠ 0)
    (first : inner m n j = inner m n (j+h)) :
    Finite (G ⧸ normalClosure ({diff m n (j+k) h} : Set G)) := by
  let L := normalClosure ({diff m n (j+k) h} : Set G)
  have he : diff m n j h = 1 := by rw [diff, first, inv_mul_cancel]
  have sub : normalClosure ({diff m n j h, diff m n (j+k) h} : Set G) ≤ L := by
    apply normalClosure_le_normal
    exact Set.pair_subset_iff.mpr ⟨he.symm ▸ L.one_mem, subset_normalClosure (Set.mem_singleton _)⟩
  have := finiteIndex_iff_finite_quotient.mpr (finite_quotient five gen j k h hk hh)
  have : L.FiniteIndex := finiteIndex_of_le sub
  exact finiteIndex_iff_finite_quotient.mp this

/-- The extra hypothesis says precisely that the second match holds in all
finite images. The quotient has already been proved finite without it. -/
theorem internal (five : Five G) {m n : G} (gen : closure ({m,n} : Set G) = ⊤)
    (j k h : ℕ) (hk : k % 5 ≠ 0) (hh : h % 5 ≠ 0)
    (first : inner m n j = inner m n (j+h))
    (deep : diff m n (j+k) h ∈ K G) :
    normalClosure ({diff m n (j+k) h} : Set G) = K G ∧
    normalClosure ({⟨diff m n (j+k) h,deep⟩} : Set (K G)) = ⊤ := by
  have fin := one_more five gen j k h hk hh first
  have idx := finiteIndex_iff_finite_quotient.mpr fin
  have le : normalClosure ({diff m n (j+k) h} : Set G) ≤ K G :=
    normalClosure_le_normal (Set.singleton_subset_iff.mpr deep)
  have : (K G).FiniteIndex := finiteIndex_of_le le
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  exact ⟨le_antisymm le (K_le _), (JI.single_relation five _).mp fin⟩

#print axioms one_more
#print axioms internal
end Burnside5.Burnside.InnerMatches
