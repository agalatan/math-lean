-- ResidualDefect.lean
import TwoPass
open Burnside Subgroup
namespace PalindromeStep
open Residual
variable {G : Type} [Group G]

def rel (y t : G) := cm (defect (defect y t) t) t

theorem rel_iff (h : Five G) (y t : G) :
    rel y t = 1 ↔ Finite (closure ({y,t} : Set G)) := by
  rw [twice h,rel,Triangle.cm_one_iff]

theorem natural_rel {D : Type} [Group D] (q : G →* D) (y t : G) :
    q (rel y t) = rel (q y) (q t) := by
  simp only [rel,defect,pal,cm,cj,map_mul,map_inv,map_pow]

theorem finite_mod (h : Five G) {y t : G} (gen : closure ({y,t} : Set G) = ⊤)
    (N : Subgroup G) [N.Normal] : rel y t ∈ N ↔ Finite (G ⧸ N) := by
  let q := QuotientGroup.mk' N
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective N
  have eq : rel y t ∈ N ↔ q (rel y t) = 1 := (QuotientGroup.eq_one_iff _).symm
  rw [eq,natural_rel,rel_iff (five_of_surjective h q sur), generated_of_surjective gen q sur]
  exact ⟨fun _ => Finite.of_surjective (⊤ : Subgroup (G ⧸ N)).subtype
    (fun z => ⟨⟨z,mem_top z⟩,rfl⟩), fun _ => inferInstance⟩

theorem in_residual (h : Five G) {y t : G} (gen : closure ({y,t} : Set G) = ⊤) :
    rel y t ∈ K G := by
  apply mem_K_iff_normal.mpr
  intro N _ _
  exact (finite_mod h gen N).mpr (finiteIndex_iff_finite_quotient.mp inferInstance)

theorem normal_generators (h : Five G) {y t : G} (gen : closure ({y,t} : Set G) = ⊤) :
    normalClosure ({rel y t} : Set G) = K G ∧
    normalClosure ({⟨rel y t,in_residual h gen⟩} : Set (K G)) = ⊤ := by
  have Q := (finite_mod h gen (normalClosure ({rel y t} : Set G))).mp
      (subset_normalClosure (Set.mem_singleton _))
  have := finiteIndex_iff_finite_quotient.mpr Q
  refine ⟨le_antisymm (normalClosure_le_normal (Set.singleton_subset_iff.mpr
    (in_residual h gen))) (K_le _),?_⟩
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have := (PC.residual_bound_of_step PC.step h gen).1
  exact (JI.single_relation h _).mp Q

theorem triple {H : Type} [Group H] (h : Five H) (y t : H) :
    Finite (closure ({y,t} : Set H)) ↔ defect (defect (defect y t) t) t = 1 := by
  constructor
  · intro f
    have e := (rel_iff h y t).mpr f
    change pal (rel y t) t = 1
    rw [e,pal,cj]; simp
  · intro e
    apply (descent h y t).mp
    apply (descent h _ t).mp
    apply (descent h _ t).mp
    exact Engel.finite_of_zero h (n:=0) e

#print axioms normal_generators
#print axioms triple
end PalindromeStep
