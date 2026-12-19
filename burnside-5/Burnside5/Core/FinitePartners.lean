-- burnside-5/Burnside5/Core/FinitePartners.lean
import Burnside5.Core.EngelFibers
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Order.Preorder.Finite

namespace Burnside5

/-! The finite partners of an element with finite centralizer form a subgroup. -/
namespace Burnside.Engel
open Subgroup
variable {G : Type} [Group G] {y : G}

def partners (y : G) : Set G := {x : G | Finite (closure ({x,y} : Set G))}

private theorem sub_partners {U : Subgroup G} (fu : Finite U) (hy : y ∈ U) :
    (U : Set G) ⊆ partners y := by
  intro x hx
  have le : closure ({x,y} : Set G) ≤ U :=
    (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨hx,hy⟩)
  exact Finite.of_injective _ (Subgroup.inclusion_injective le)

private theorem norm_partners (h : Five G) {U : Subgroup G} (fu : Finite U) (hy : y ∈ U) :
    ((normalizer (U : Set G) : Subgroup G) : Set G) ⊆ partners y := by
  intro x hx
  have ey : cj y x ∈ U := (mem_normalizer_iff''.mp hx y).mp hy
  have le : closure ({y,cj y x} : Set G) ≤ U :=
    (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨hy,ey⟩)
  have f := (Single.adjacent h y x).mp
    (Finite.of_injective _ (Subgroup.inclusion_injective le))
  change Finite (closure ({x,y} : Set G))
  rw [Set.pair_comm]
  exact f

private theorem larger (h : Five G) {I U : Subgroup G} (fu : Finite U) (lt : I < U) :
    I < U ⊓ normalizer I := by
  have pg : IsPGroup 5 U := by
    intro g
    exact ⟨1,by rw [pow_one]; exact Subtype.ext (h g.val)⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have := pg.isNilpotent
  have e := Group.normalizerCondition_of_isNilpotent (I.subgroupOf U)
    (lt_top_iff_ne_top.mpr (fun q => lt.not_ge (subgroupOf_eq_top.mp q)))
  rw [← subgroupOf_normalizer_eq lt.le] at e
  refine lt_of_le_not_ge (le_inf lt.le le_normalizer) ?_
  exact fun q => e.not_ge (fun g hg => q (show g.val ∈ U ⊓ normalizer I from ⟨g.property,hg⟩))

private def bad (y : G) : Set (Subgroup G) :=
  {I | ∃ U V : Subgroup G, Finite U ∧ Finite V ∧ y ∈ I ∧
    I = U ⊓ V ∧ ¬ Finite (↥(U ⊔ V))}

private theorem bad_finite (hs : (partners y).Finite) : (bad y).Finite := by
  refine Set.Finite.of_injOn (f := fun U : Subgroup G => (U : Set G)) ?_ ?_ hs.powerset
  · rintro I ⟨U,V,fu,_,hy,rfl,_⟩
    exact fun _ hx => sub_partners fu hy.1 hx.1
  · intro U _ V _ e
    exact SetLike.coe_injective e

theorem finite_join (h : Five G) (hs : (partners y).Finite)
    {A B : Subgroup G} (fa : Finite A) (fb : Finite B) (ha : y ∈ A) (hb : y ∈ B) :
    Finite (↥(A ⊔ B)) := by
  by_contra nf
  have nonempty : (bad y).Nonempty := ⟨A ⊓ B,A,B,fa,fb,⟨ha,hb⟩,rfl,nf⟩
  obtain ⟨I,⟨U,V,fu,fv,hy,eqI,fail⟩,maxI⟩ := (bad_finite hs).exists_maximal nonempty
  have iu : I ≤ U := eqI.le.trans inf_le_left
  have iv : I ≤ V := eqI.le.trans inf_le_right
  have fi : Finite I := Finite.of_injective _ (inclusion_injective iu)
  let N : Subgroup G := normalizer (I : Set G)
  have fn : Finite N := hs.subset (norm_partners h fi hy)
  have combine {R S : Subgroup G} (fr : Finite R) (fs : Finite S) (lt : I < R ⊓ S) :
      Finite (↥(R ⊔ S)) := by
    by_contra e
    exact lt.not_ge (maxI ⟨R,S,fr,fs,lt.le hy,rfl,e⟩ lt.le)
  have lu : I < U := lt_of_le_of_ne iu (by
    intro e
    have le : U ≤ V := e ▸ iv
    rw [sup_of_le_right le] at fail
    exact fail fv)
  have lv : I < V := lt_of_le_of_ne iv (by
    intro e
    have le : V ≤ U := e ▸ iu
    rw [sup_of_le_left le] at fail
    exact fail fu)
  have grow : I < U ⊓ N := larger h fu lu
  have d : I < (U ⊔ N) ⊓ (V ⊔ N) :=
    grow.trans_le (inf_le_right.trans (le_inf le_sup_right le_sup_right))
  have big := combine (combine fu fn grow) (combine fv fn (larger h fv lv)) d
  have le : U ⊔ V ≤ (U ⊔ N) ⊔ (V ⊔ N) := sup_le_sup le_sup_left le_sup_left
  exact fail (Finite.of_injective _ (inclusion_injective le))

private theorem pair_sub (h : Five G) (hs : (partners y).Finite) :
    ∃ M : Subgroup G, (M : Set G) = partners y ∧ y ∈ M := by
  let H (x : G) := closure ({x,y} : Set G)
  have hy (x : G) : y ∈ H x := subset_closure (by simp)
  have hx (x : G) : x ∈ H x := subset_closure (by simp)
  have self : Finite (H y) := Fibonacci.finite_pair h (by
    simp [cj])
  let D : Subgroup G := {
    carrier := partners y
    one_mem' := sub_partners self (hy y) (H y).one_mem
    inv_mem' := by
      intro x ex
      exact sub_partners (U := H x) ex (hy x) ((H x).inv_mem (hx x))
    mul_mem' := by
      intro x z ex ez
      have fin := finite_join h hs (A := H x) (B := H z) ex ez (hy x) (hy z)
      have le : H x ≤ H x ⊔ H z := le_sup_left
      have re : H z ≤ H x ⊔ H z := le_sup_right
      exact sub_partners (U := H x ⊔ H z) fin (le (hy x))
        ((H x ⊔ H z : Subgroup G).mul_mem (le (hx x)) (re (hx z))) }
  exact ⟨D,rfl,self⟩

theorem finite_block (h : Five G) (y : G) [Finite (centralizer ({y} : Set G))] :
    ∃ M : Subgroup G, Finite M ∧ y ∈ M ∧
      (∀ x, x ∈ M ↔ Finite (closure ({x,y} : Set G))) ∧
      normalizer (M : Set G) = M ∧
      Nat.card M ≤ Nat.card (centralizer ({y} : Set G))^6 := by
  have bound : Finite (partners y) ∧ Nat.card (partners y) ≤
      Nat.card (centralizer ({y} : Set G))^6 := finite_partners h y
  obtain ⟨M,e,hy⟩ := pair_sub h bound.1
  have fm : Finite M := by change Finite (M : Set G); rw [e]; exact bound.1
  refine ⟨M,fm,hy,?_,le_antisymm ?_ le_normalizer,?_⟩
  · intro x
    change x ∈ (M : Set G) ↔ x ∈ partners y
    rw [e]
  · have le := norm_partners h fm hy
    rw [← e] at le
    exact le
  · change Nat.card (M : Set G) ≤ _
    rw [e]
    exact bound.2

theorem conjugate_test (h : Five G) (y g k : G) :
    Finite (closure ({cj y g,cj y k} : Set G)) ↔ g * k⁻¹ ∈ partners y := by
  let f := (MulAut.conj k).toMonoidHom
  have E : f (cj y g) = cj y (g*k⁻¹) := by
    simp [f,MulAut.conj_apply,cj,mul_assoc]
  have F : f (cj y k) = y := by simp [f,MulAut.conj_apply,cj,mul_assoc]
  change _ ↔ Finite (closure ({g*k⁻¹,y} : Set G))
  have e := naturality f (cj y g) (cj y k) 6
  rw [E,F] at e
  rw [Set.pair_comm (g*k⁻¹),← Single.adjacent h y (g*k⁻¹), Set.pair_comm y (cj y _),
    pair_iff_six h,pair_iff_six h,← e]
  exact ⟨fun a => by rw [a,map_one],fun a =>
    (MulAut.conj k).injective (a.trans (map_one f).symm)⟩

theorem infinite_family (h : Five G) (y : G) [Finite (centralizer ({y} : Set G))]
    [Infinite G] : ∃ g : ℕ → G, ∀ i j, i ≠ j →
      ¬ Finite (closure ({cj y (g i),cj y (g j)} : Set G)) := by
  obtain ⟨M,fm,_,mem,_,_⟩ := finite_block h y
  have : Infinite (G ⧸ M) := by
    refine not_finite_iff_infinite.mp fun fin => ?_
    have fG : Finite G :=
      Finite.of_equiv _ (groupEquivQuotientProdSubgroup (s := M)).symm
    exact (not_finite_iff_infinite.mpr (inferInstance : Infinite G)) fG
  let a := Infinite.natEmbedding (G ⧸ M)
  choose r hr using fun i : ℕ => QuotientGroup.mk_surjective (a i)
  refine ⟨fun i => (r i)⁻¹, fun i j ne e => ne (a.injective ?_)⟩
  rw [← hr i,← hr j,QuotientGroup.eq]
  apply (mem _).mpr
  have E := (conjugate_test h y _ _).mp e
  rw [inv_inv] at E
  exact E

end Burnside.Engel

end Burnside5
