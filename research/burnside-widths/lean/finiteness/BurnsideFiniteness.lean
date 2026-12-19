-- BurnsideFiniteness.lean
import Linear
import Combined
import ResidualPairs
import StarPair
import Dual
import TwoSlopes

open Burnside Subgroup
namespace PalindromeStep

theorem for_free :
    Finite Free.B ↔ Commute (defect (defect Free.x Free.y) Free.y) Free.y := by
  rw [← twice Free.five, Free.generated]
  exact ⟨fun _ => inferInstance,fun _ => Finite.of_surjective (⊤ : Subgroup Free.B).subtype
    (fun z => ⟨⟨z,mem_top z⟩,rfl⟩)⟩

theorem for_free_linear :
    Finite Free.B ↔
      defect (defect Free.x Free.y) Free.y =
        (cm (cm (defect Free.x Free.y) Free.y) Free.y)^2 := by
  rw [← linear Free.five, Free.generated]
  exact ⟨fun _ => inferInstance,fun _ => Finite.of_surjective (⊤ : Subgroup Free.B).subtype
    (fun z => ⟨⟨z,mem_top z⟩,rfl⟩)⟩

-- A second application starts from a pair inside the residual.
variable {G : Type} [Group G]
theorem rel_step (h : Five G) (y t : G) :
    Finite (closure ({rel y t,t} : Set G)) ↔ Finite (closure ({y,t} : Set G)) :=
  ((Engel.step h _ _).trans (descent h _ _)).trans (descent h _ _)

theorem inner_test (h : Five G) (y t : G) :
    rel (rel y t) (cj (rel y t) t) = 1 ↔ Finite (closure ({y,t} : Set G)) := by
  rw [rel_iff h,Single.adjacent h,rel_step h]

theorem inner_normal (h : Five G) {y t : G} (gen : closure ({y,t} : Set G) = ⊤)
    (a : Residual.K G) (ha : a.val = rel (rel y t) (cj (rel y t) t)) :
    normalClosure ({a} : Set (Residual.K G)) = ⊤ := by
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have := (PC.residual_bound_of_step PC.step h gen).1
  apply (JI.single_relation h _).mp
  let L := normalClosure ({a.val} : Set G)
  let q := QuotientGroup.mk' L
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective L
  have E0 : q a.val = 1 := (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_singleton _))
  have E := (congrArg (fun w : G => q w) ha.symm).trans E0
  rw [natural_rel,natural_rel,show q (cj (rel y t) t) = cj (rel (q y) (q t)) (q t) by
    rw [cj,map_mul,map_mul,map_inv,natural_rel];rfl,
    inner_test (Residual.five_of_surjective h q sur),Residual.generated_of_surjective gen q sur] at E
  exact Finite.of_surjective (⊤ : Subgroup (G ⧸ L)).subtype (fun z => ⟨⟨z,mem_top z⟩,rfl⟩)

#print axioms for_free
#print axioms for_free_linear
#print axioms inner_test
#print axioms inner_normal
#print axioms pal_finite
#print axioms finite_if
#print axioms finite_if_linear
#print axioms table
#print axioms commuting
#print axioms Pentagon.Realization.literal_compression
end PalindromeStep

#print axioms Combined.both
#print axioms Combined.finite
