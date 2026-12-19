-- codex-2f29. The fixed-depth pair, with the finite-quotient input isolated.
import ThreeTable

namespace Burnside5.Burnside.InnerMatches
open Subgroup Residual
variable {G : Type*} [Group G]

def third (x y : G) (j : ℕ) := inner x (mark x y 3) j

theorem map_third {H : Type*} [Group H] (f : G →* H) (x y : G) (j : ℕ) :
    f (third x y j) = third (f x) (f y) j := by
  simp only [third,map_inner,mark,cj,map_mul,map_inv]

theorem descend (five : Five G) (x y : G) (j : ℕ)
    (a : third x y j = 1) (b : third x y (j+1) = 1) :
    Finite (closure ({x,y} : Set G)) :=
  (Single.adjacent five x y).mp ((Single.adjacent five x (mark x y 1)).mp
    ((Single.adjacent five x (mark x y 2)).mp
      (consecutive_zeros five x (mark x y 3) j a b)))

/-- Killing these two elements gives a finite quotient without using the finite table. -/
theorem third_quotient (five : Five G) {x y : G} (gen : closure ({x,y} : Set G) = ⊤)
    (j : ℕ) : Finite (G ⧸ normalClosure ({third x y j,third x y (j+1)} : Set G)) := by
  let L := normalClosure ({third x y j,third x y (j+1)} : Set G)
  let f := QuotientGroup.mk' L
  have sur : Function.Surjective f := QuotientGroup.mk'_surjective L
  have kill (i) (hi : third x y i ∈ L) : third (f x) (f y) i = 1 := by
    rw [← map_third]
    exact (QuotientGroup.eq_one_iff _).mpr hi
  have fin := descend (five_of_surjective five f sur) (f x) (f y) j
    (kill _ (subset_normalClosure (by simp))) (kill _ (subset_normalClosure (by simp)))
  rw [generated_of_surjective gen f sur] at fin
  exact Finite.of_surjective (⊤ : Subgroup (G ⧸ L)).subtype
    (fun z => ⟨⟨z,mem_top z⟩,rfl⟩)

theorem third_local (five : Five G) {x y : G} (gen : closure ({x,y} : Set G) = ⊤)
    (j : ℕ) (u : third x y j ∈ LF.radical G)
    (v : third x y (j+1) ∈ LF.radical G) : Finite G := by
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have : (normalClosure ({third x y j,third x y (j+1)} : Set G)).FiniteIndex :=
    finiteIndex_iff_finite_quotient.mpr (third_quotient five gen j)
  exact LF.finite_of_quotient (finiteIndex_iff_finite_quotient.mp
    (finiteIndex_of_le (normalClosure_le_normal (Set.pair_subset_iff.mpr ⟨u,v⟩))))

section Small
variable {H : Type} [Group H]

theorem third_of_pair (step : PC.Step) (five : Five H) (x y : H)
    (fin : Finite (closure ({x,y} : Set H))) (j : ℕ) : third x y j = 1 := by
  let L := closure ({x,y} : Set H)
  let a : L := ⟨x,subset_closure (by simp)⟩
  let b : L := ⟨y,subset_closure (by simp)⟩
  have hl : Five L := fun z => Subtype.ext (five z.val)
  have he : third a b j = 1 := depth_three_table step hl a b j
  have e := congrArg L.subtype he
  rw [map_third,map_one] at e
  exact e

theorem third_mem (step : PC.Step) (five : Five H) (x y : H) (j : ℕ) :
    third x y j ∈ K H := by
  apply mem_K_iff_normal.mpr
  intro L _ _
  let f := QuotientGroup.mk' L
  have hf := five_of_surjective five f (QuotientGroup.mk'_surjective L)
  have e : third (f x) (f y) j = 1 := depth_three_table step hf _ _ _
  rw [← map_third] at e
  exact (QuotientGroup.eq_one_iff _).mp e

theorem third_normal (step : PC.Step) (five : Five H) {x y : H}
    (gen : closure ({x,y} : Set H) = ⊤) (j : ℕ) :
    normalClosure ({third x y j,third x y (j+1)} : Set H) = K H ∧
    normalClosure ({⟨third x y j,third_mem step five x y j⟩,
      ⟨third x y (j+1),third_mem step five x y (j+1)⟩} : Set (K H)) = ⊤ := by
  let L := normalClosure ({third x y j,third x y (j+1)} : Set H)
  have fin : Finite (H ⧸ L) := third_quotient five gen j
  have : L.FiniteIndex := finiteIndex_iff_finite_quotient.mpr fin
  have le : L ≤ K H := normalClosure_le_normal (Set.pair_subset_iff.mpr
    ⟨third_mem step five x y j,third_mem step five x y (j+1)⟩)
  have : (K H).FiniteIndex := finiteIndex_of_le le
  have : Group.FG H := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  refine ⟨le_antisymm le (K_le _), (JI.ambient_iff_internal five _).mp ?_⟩
  rw [Set.image_pair]
  exact fin

theorem third_iff (five : Five H) (x y : H) (j : ℕ) :
    Finite (closure ({x,y} : Set H)) ↔ third x y j = 1 ∧ third x y (j+1) = 1 :=
  ⟨fun f => ⟨third_of_pair PC.step five x y f j,third_of_pair PC.step five x y f (j+1)⟩,
   fun e => descend five x y j e.1 e.2⟩

theorem free_third (j : ℕ) :
    Finite Free.B ↔ third Free.x Free.y j = 1 ∧ third Free.x Free.y (j+1) = 1 := by
  refine ⟨fun _ => ⟨depth_three_table PC.step Free.five _ _ _,depth_three_table PC.step
    Free.five _ _ _⟩,fun e => ?_⟩
  have fin := descend Free.five Free.x Free.y j e.1 e.2
  rw [Free.generated] at fin
  exact Finite.of_surjective (⊤ : Subgroup Free.B).subtype (fun z => ⟨⟨z,mem_top z⟩,rfl⟩)

theorem free_normal (j : ℕ) :
    normalClosure ({third Free.x Free.y j,third Free.x Free.y (j+1)} : Set Free.B) = K Free.B :=
  (third_normal PC.step Free.five Free.generated j).1

theorem finite_image {G : Type} [Group G] [Finite G] (h : Five G)
    (f : H →* G) (x y : H) (j : ℕ) : f (third x y j) = 1 := by
  rw [map_third]
  exact depth_three_table PC.step h _ _ _

end Small
#print axioms map_third
#print axioms descend
#print axioms third_quotient
#print axioms third_local
#print axioms third_of_pair
#print axioms third_mem
#print axioms third_normal
#print axioms third_iff
#print axioms free_third
#print axioms free_normal
#print axioms finite_image
end Burnside5.Burnside.InnerMatches
