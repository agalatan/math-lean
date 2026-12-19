-- Burnside5/Core/FiberFinite.lean
import Burnside5.Core.Fibers

namespace Burnside5

namespace Burnside.Fibers
open Subgroup Residual LF
variable {G : Type} [Group G]

def Orb (v : G) : Set G := (fun k : K G => cj v k.val) '' Set.univ

theorem shift_subset (v : G) (a : K G) {b : G} (hb : b ∈ Orb v) :
    cj b a.val ∈ Orb v := by
  obtain ⟨k,_,rfl⟩ := hb
  refine ⟨k*a,Set.mem_univ _,?_⟩
  change cj v (k.val*a.val) = cj (cj v k.val) a.val
  unfold cj; group

theorem finite_actions (u v : G) (gen : differences u (K G) = K G)
    (fin : (cm u '' Orb v).Finite) (z : G) (hz : z ∈ K G) :
    (cj z '' Orb v).Finite := by
  let S := Orb v
  let A : Subgroup G := {
    carrier := {z | (cj z '' S).Finite}
    one_mem' := (Set.finite_singleton 1).subset (by
      rintro _ ⟨k,_,rfl⟩
      simp [cj])
    inv_mem' := by
      intro a ha
      apply ((show (cj a '' S).Finite from ha).image Inv.inv).subset
      rintro _ ⟨k,hk,rfl⟩
      exact ⟨_,⟨k,hk,rfl⟩,by simp [cj,mul_assoc]⟩
    mul_mem' := by
      intro a b ha hb
      have hh := (show (cj a '' S).Finite from ha).prod (show (cj b '' S).Finite from hb)
      apply (hh.image (fun p => p.1*p.2)).subset
      rintro _ ⟨k,hk,rfl⟩
      exact ⟨(_, _),⟨⟨k,hk,rfl⟩,⟨k,hk,rfl⟩⟩,by simp [cj,mul_assoc]⟩ }
  have hu : (cj u '' S).Finite := by
    apply (fin.image (u * ·)).subset
    rintro _ ⟨k,hk,rfl⟩
    exact ⟨_,⟨k,hk,rfl⟩,by simp [cm]⟩
  have act (a : K G) : cj u a.val ∈ A := by
    apply (hu.image (fun t => cj t a.val)).subset
    rintro _ ⟨k,hk,rfl⟩
    refine ⟨_,⟨_,shift_subset _ a⁻¹ hk,rfl⟩,?_⟩
    change cj (cj u (cj k a.val⁻¹)) a.val = cj (cj u a.val) k
    unfold cj; group
  have inc : differences u (K G) ≤ A := by
    apply (closure_le _).mpr
    rintro _ ⟨k,hk,rfl⟩
    exact A.mul_mem (A.inv_mem (show u ∈ A from hu)) (act ⟨k,hk⟩)
  rw [gen] at inc
  exact inc hz

end Burnside.Fibers

namespace Burnside.Fibers
open Subgroup Residual LF
variable {G : Type} [Group G]

theorem finite_of_actions [Group.FG G] [(K G).FiniteIndex] (h : Five G)
    {u v : G} (hu : differences u (K G) = K G) (hv : differences v (K G) = K G)
    (fin : (cm u '' Orb v).Finite) : Finite G := by
  let f := QuotientGroup.mk' (C G)
  let J := (centralizer ({f v} : Set _)).comap (f.comp (K G).subtype)
  obtain ⟨s,hs,hf⟩ := (Subgroup.fg_iff (K G)).mp
    ((Group.fg_iff_subgroup_fg _).mp inferInstance)
  have : Finite s := hf.to_subtype
  have act (a : s) : Finite (cj a.val '' Orb v) :=
    (finite_actions _ _ hu fin _ (hs.le (subset_closure a.property))).to_subtype
  let b (k : K G) := k.val * v * k.val⁻¹
  have bo (k : K G) : b k ∈ Orb v :=
    ⟨k⁻¹,Set.mem_univ _,by simp [cj,b]⟩
  let tag (k : K G) (a : s) : (cj a.val '' Orb v) := ⟨_,⟨b k,bo k,rfl⟩⟩
  have same (k l : K G) (e : tag k = tag l) : k⁻¹*l ∈ J := by
    have hc : b k * (b l)⁻¹ ∈ C G := by
      unfold C
      rw [← hs,centralizer_closure]
      apply mem_centralizer_iff.mpr
      intro z hz
      have et : cj z (b k) = cj z (b l) := congrArg Subtype.val (congrFun e ⟨z,hz⟩)
      calc
        _ = b k * cj z (b k) * (b l)⁻¹ := by unfold cj; group
        _ = _ := by rw [et]; unfold cj; group
    have he : f (b k * (b l)⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr hc
    rw [map_mul,map_inv,mul_inv_eq_one] at he
    simp only [b,map_mul,map_inv] at he
    change f (k.val⁻¹*l.val) ∈ centralizer ({f v} : Set _)
    apply mem_centralizer_singleton_iff.mpr
    rw [map_mul,map_inv]
    show _ * _ = _ * _
    calc
      _ = (f k.val)⁻¹ * (f l.val * f v * (f l.val)⁻¹) * f l.val := by group
      _ = _ := by rw [← he]; group
  have : J.FiniteIndex := by
    apply finiteIndex_iff_finite_quotient.mpr
    apply Finite.of_injective (fun q : K G ⧸ J => tag (Quotient.out q))
    intro a b eq
    have he := QuotientGroup.eq.mpr (same _ _ eq)
    simpa only [Quotient.out_eq] using he
  have top := finiteIndex_eq_top J
  have le : K G ≤ C G := by
    conv_lhs => rw [← hv]
    apply (closure_le _).mpr
    rintro _ ⟨k,hk,rfl⟩
    have m : (⟨k,hk⟩ : K G) ∈ J := top.symm ▸ mem_top _
    have eq := Square.cm_eq_one.mpr (mem_centralizer_singleton_iff.mp
      (show f k ∈ centralizer ({f v} : Set _) from m)).symm
    apply (QuotientGroup.eq_one_iff _).mp
    change f (cm v k) = 1
    simpa only [cm,cj,map_inv,map_mul] using eq
  have : Group.IsPerfect (K G) := perfect h
  have eq : ⁅K G,K G⁆ = ⊥ := commutator_eq_bot_iff_le_centralizer.mpr le
  rw [Subgroup.commutator_eq_self] at eq
  exact finite_iff_K_eq_bot.mpr eq

end Burnside.Fibers

namespace Burnside.Fibers
open Subgroup Residual LF Axis
variable {G : Type} [Group G] {x y : G}

def values (u v a : G) : Set G := (fun k => cm u (cj v (k*a))) '' (K G : Set G)

theorem one_fiber [Group.FG G] [(K G).FiniteIndex] (h : Five G)
    {u v : G} (hu : differences u (K G) = K G) (hv : differences v (K G) = K G)
    (a : G) : Finite G ↔ (values u v a).Finite := by
  refine ⟨fun _ => Set.toFinite _,fun e => ?_⟩
  apply finite_of_actions h (conj_generate hu a⁻¹) hv
  apply (e.image (fun z => cj z a⁻¹)).subset
  rintro _ ⟨_,⟨k,_,rfl⟩,rfl⟩
  exact ⟨_,⟨k.val,k.property,rfl⟩,by unfold cm cj; group⟩

theorem generator (h : Five G) (gen : closure ({x,y} : Set G) = ⊤) :
    differences x (K G) = K G := by
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have := (PC.residual_bound_of_step PC.step h gen).1
  apply (Axis.finite_iff_differences h _).mp
  let f := QuotientGroup.mk' (Axis.N x)
  have sur : Function.Surjective f := QuotientGroup.mk'_surjective _
  have : Group.FG (G ⧸ Axis.N x) := Group.fg_of_surjective sur
  have e : f x = 1 := (QuotientGroup.eq_one_iff _).mpr (Axis.mem _)
  let q := QuotientGroup.mk' (FC.radical (G ⧸ Axis.N x))
  have gq := generated_of_surjective (generated_of_surjective gen f sur) q
    (QuotientGroup.mk'_surjective _)
  apply FC.finite_of_trivial
  apply FC.trivial_of_commute (FC.rigid (five_of_surjective h f sur)) gq
  rw [e,map_one]
  exact Square.cm_eq_one.mpr (Commute.one_left _)

theorem generators (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (a : G) : Finite G ↔ (values x y a).Finite := by
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have := (PC.residual_bound_of_step PC.step h gen).1
  exact one_fiber h (generator h gen) (generator h (by rw [Set.pair_comm,gen])) a

theorem axes (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (i j : Bool) (a : G) : Finite G ↔ (values (w i x y) (w j x y) a).Finite := by
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have := (PC.residual_bound_of_step PC.step h gen).1
  exact one_fiber h (differences_generate h gen i) (differences_generate h gen j) a

theorem mixed_internal [Group.FG G] [(K G).FiniteIndex] (h : Five G)
    {u v : G} (hu : differences u (K G) = K G)
    (hv : differences v (K G) = K G) (a : G) :
    normalClosure ((K G).subtype ⁻¹' shifts u v a) = ⊤ := by
  apply (JI.ambient_iff_internal h _).mp
  have e : (K G).subtype '' ((K G).subtype ⁻¹' shifts u v a) = shifts u v a := by
    refine Set.image_preimage_eq_of_subset ?_
    intro z hz
    exact ⟨⟨z,shift_mem _ _ _ hz⟩,rfl⟩
  rw [e,mixed hu hv]
  exact finiteIndex_iff_finite_quotient.mp inferInstance

end Burnside.Fibers

end Burnside5
