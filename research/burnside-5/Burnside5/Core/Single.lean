-- Burnside5/Core/Single.lean
import Burnside5.Core.TripleCentral
import Burnside5.Core.FibonacciJI
import Burnside5.Core.JIWord
import Mathlib.GroupTheory.PGroup

namespace Burnside5

/-! Single ordinary normal generation, including inside the finite residual. -/
namespace Burnside.Single
open Subgroup Residual Fibonacci

theorem finite_commutes {G : Type} [Group G] {a y : G} (h : Five G)
    (rigid : ∀ z, Commute z a → Commute z (cj a y) → z = 1)
    (fin : Finite (closure ({a,cj a y} : Set G))) :
    IsMulCommutative (closure ({a,cj a y} : Set G)) := by
  let L := closure ({a,cj a y} : Set G)
  have pg : IsPGroup 5 L := by
    intro g
    exact ⟨1,by rw [pow_one]; exact Subtype.ext (h g.val)⟩
  let u : L := ⟨a,subset_closure (by simp)⟩
  let v : L := ⟨cj a y,subset_closure (by simp)⟩
  have sm : Subsingleton L := by
    by_contra hn
    have : Nontrivial L := not_subsingleton_iff_nontrivial.mp hn
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have := pg.center_nontrivial
    obtain ⟨z,hz⟩ := exists_ne (1 : center L)
    have f (t : L) : Commute z.val.val t.val := by
      exact congrArg (fun w : L => w.val) (mem_center_iff.mp z.property t).symm
    apply hz
    exact Subtype.ext (Subtype.ext (rigid z.val.val (f u) (f v)))
  exact isMulCommutative_iff.mpr (fun _ _ => Subsingleton.elim _ _)

/-- The adjacent pair is finite exactly when the original pair is. -/
theorem adjacent {G : Type*} [Group G] (h : Five G) (a b : G) :
    Finite (closure ({a,cj a b} : Set G)) ↔ Finite (closure ({a,b} : Set G)) := by
  constructor
  · intro ff
    by_contra hi
    obtain ⟨D,hn,hd,ff',nc⟩ := just_infinite_pair h hi ff
    let q := QuotientGroup.mk' D
    have sur : Function.Surjective q := QuotientGroup.mk'_surjective D
    have e := five_of_surjective Free.five q sur
    have gen := generated_of_surjective Free.generated q sur
    have := Group.fg_of_surjective sur
    obtain ⟨inf,ji⟩ := (JI.kernel_iff D).mp hd
    exact nc (finite_commutes e (fun _ => Triple.ji_central e gen inf ji) ff')
  · intro fin
    let L := closure ({a,b} : Set G)
    have ha : a ∈ L := subset_closure (by simp)
    have hb : b ∈ L := subset_closure (by simp)
    have le : closure ({a,cj a b} : Set G) ≤ L :=
      (closure_le _).mpr (Set.pair_subset_iff.mpr
        ⟨ha,L.mul_mem (L.mul_mem (L.inv_mem hb) ha) hb⟩)
    exact Finite.of_injective _ (Subgroup.inclusion_injective le)

variable {G : Type} [Group G] {x y : G}

theorem finite_iff (h : Five G) (gen : closure ({x,y} : Set G) = ⊤) :
    Finite G ↔ a5 x y = 1 := by
  constructor
  · intro fin
    exact MonoidHom.mem_ker.mp (finite_image_kills_K (MonoidHom.id G) (in_residual h gen))
  · intro hz
    by_contra hi
    obtain ⟨a,b,ii,ff,_⟩ := obstruction h gen hi hz
    exact ii ((adjacent h a b).mp ff)

theorem quotient (h : Five G) (gen : closure ({x,y} : Set G) = ⊤) :
    Finite (G ⧸ normalClosure ({a5 x y} : Set G)) := by
  let L := normalClosure ({a5 x y} : Set G)
  let q := QuotientGroup.mk' L
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective L
  apply (finite_iff (five_of_surjective h q sur) (generated_of_surjective gen q sur)).mpr
  rw [← map_a5]
  exact (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_singleton _))

theorem ordinary (h : Five G) (gen : closure ({x,y} : Set G) = ⊤) :
    normalClosure ({a5 x y} : Set G) = K G := by
  have := finiteIndex_iff_finite_quotient.mpr (quotient h gen)
  exact le_antisymm (normalClosure_le_normal (Set.singleton_subset_iff.mpr (in_residual h gen)))
    (K_le _)

theorem internal (h : Five G) (gen : closure ({x,y} : Set G) = ⊤) :
    normalClosure ({⟨a5 x y,in_residual h gen⟩} : Set (K G)) = ⊤ := by
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have := (PC.residual_bound_of_step PC.step h gen).1
  exact (JI.single_relation h _).mp (quotient h gen)

theorem free_ordinary :
    normalClosure ({a5 Free.x Free.y} : Set Free.B) = K Free.B :=
  ordinary Free.five Free.generated

theorem free_internal :
    normalClosure ({⟨a5 Free.x Free.y,free_mem⟩} : Set (K Free.B)) = ⊤ :=
  internal Free.five Free.generated

end Burnside.Single

end Burnside5
