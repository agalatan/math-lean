-- Burnside5/Core/FCLift.lean
import Burnside5.Core.LiftGenerating
import Burnside5.Core.DiagonalLift

namespace Burnside5

/-!
Gaschütz lifting in rank two for a quotient by the union of finite normal
subgroups of a group of exponent five. The elementary abelian step uses
only the fact that a proper subgroup has order at most five.
-/
namespace Burnside.FC
open Subgroup Residual

section Abelian
variable {A : Type*} [CommGroup A] [Finite A] {x y u v : A}

private theorem card_bound (five : Five A) (gen : closure ({x,y} : Set A) = ⊤) :
    Nat.card A ≤ 25 := by
  let f : zpowers x × zpowers y → A := fun p => p.1.val * p.2.val
  have sur : Function.Surjective f := by
    have e : zpowers x ⊔ zpowers y = ⊤ :=
      top_of_contains_pair gen _
        ((show zpowers x ≤ zpowers x ⊔ zpowers y from le_sup_left) (mem_zpowers x))
        ((show zpowers y ≤ zpowers x ⊔ zpowers y from le_sup_right) (mem_zpowers y))
    intro z
    obtain ⟨a,ha,b,hb,h⟩ := mem_sup_of_normal_right.mp (show z ∈ zpowers x ⊔ zpowers y by
      rw [e]; exact mem_top _)
    exact ⟨(⟨a,ha⟩,⟨b,hb⟩),h⟩
  apply (Nat.card_le_card_of_surjective f sur).trans
  rw [Nat.card_prod, Nat.card_zpowers, Nat.card_zpowers]
  have bd (a : A) : orderOf a ≤ 5 :=
    Nat.le_of_dvd (by decide) (orderOf_dvd_iff_pow_eq_one.mpr (five _))
  exact Nat.mul_le_mul (bd x) (bd y)

private theorem proper_eq_line (five : Five A) (bd : Nat.card A ≤ 25)
    (H : Subgroup A) (hp : H ≠ ⊤) (hu : u ∈ H) (hne : u ≠ 1) : zpowers u = H := by
  have pq : IsPGroup 5 A := fun g => ⟨1,by simpa only [pow_one] using five g⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hi : 5 ≤ H.index := by
    have hd := (pq.to_quotient H).card_eq_or_dvd
    rw [← index_eq_card] at hd
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero H.index_ne_zero)
      (hd.resolve_left fun he => hp (index_eq_one.mp he))
  apply eq_of_le_of_card_ge (zpowers_le.mpr hu)
  rw [Nat.card_zpowers, orderOf_eq_prime (five u) hne]
  have h := Nat.mul_le_mul_left (Nat.card H) hi
  rw [H.card_mul_index] at h
  omega

private theorem adjust_right (five : Five A) (bd : Nat.card A ≤ 25)
    (N : Subgroup A) (gen : closure ({u,v} : Set A) ⊔ N = ⊤) (hu : u ≠ 1) :
    ∃ b ∈ N, closure ({u,v*b} : Set A) = ⊤ := by
  by_contra! h
  have e (b : A) (hb : b ∈ N) : v*b ∈ zpowers u := by
    rw [proper_eq_line five bd _ (h b hb) (subset_closure (Set.mem_insert _ _)) hu]
    exact subset_closure (by simp)
  have hv : v ∈ zpowers u := by simpa using e 1 N.one_mem
  have hn : N ≤ zpowers u := fun b hb => by
    simpa using (zpowers u).mul_mem ((zpowers u).inv_mem hv) (e b hb)
  have le : closure ({u,v} : Set A) ⊔ N ≤ zpowers u :=
    sup_le ((closure_le _).mpr (Set.pair_subset_iff.mpr ⟨mem_zpowers _,hv⟩)) hn
  rw [gen] at le
  apply h 1 N.one_mem
  rw [mul_one]
  exact top_unique (le.trans (zpowers_le.mpr (subset_closure (Set.mem_insert _ _))))

theorem adjust_pair (five : Five A) (gen : closure ({x,y} : Set A) = ⊤)
    (N : Subgroup A) (sur : closure ({u,v} : Set A) ⊔ N = ⊤) :
    ∃ a ∈ N, ∃ b ∈ N, closure ({u*a,v*b} : Set A) = ⊤ := by
  have bd := card_bound five gen
  by_cases hu : u = 1
  · by_cases hv : v = 1
    · have h : N = ⊤ := by simpa [hu,hv] using sur
      exact ⟨x,by rw [h]; exact mem_top _,y,by rw [h]; exact mem_top _,
        by simpa [hu,hv] using gen⟩
    · rw [Set.pair_comm] at sur
      obtain ⟨a,ha,ga⟩ := adjust_right five bd N sur hv
      exact ⟨a,ha,1,N.one_mem,by rw [mul_one, Set.pair_comm]; exact ga⟩
  · obtain ⟨b,hb,gb⟩ := adjust_right five bd N sur hu
    exact ⟨1,N.one_mem,b,hb,by rw [mul_one]; exact gb⟩

end Abelian

variable {B : Type*} [Group B] {x y : B}

theorem lift_generators (five : Five B) (gen : closure ({x,y} : Set B) = ⊤)
    (u v : B ⧸ radical B) (sur : closure ({u,v} : Set (B ⧸ radical B)) = ⊤) :
    ∃ a b : B, closure ({a,b} : Set B) = ⊤ ∧
      QuotientGroup.mk' (radical B) a = u ∧ QuotientGroup.mk' (radical B) b = v := by
  let R := radical B
  let π := QuotientGroup.mk' R
  let f : B →* Group.Abelianization B := Group.Abelianization.of
  have fs : Function.Surjective f := Group.Abelianization.surjective_of B
  have : Group.FG B := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have : Group.FG (Group.Abelianization B) := Group.fg_of_surjective fs
  have : Finite (Group.Abelianization B) := CommGroup.finite_of_fg_isMulTorsion _
    (IsMulTorsion.of_surjective fs (torsion_of_five five))
  obtain ⟨s,rfl⟩ := QuotientGroup.mk'_surjective R u
  obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective R v
  have hs : (closure ({s,t} : Set B)).map π = ⊤ := by
    rw [MonoidHom.map_closure, Set.image_pair]
    exact sur
  have ht := congrArg (Subgroup.comap π) hs
  rw [Subgroup.comap_map_eq, show π.ker = R from QuotientGroup.ker_mk' _, Subgroup.comap_top] at ht
  have hg := congrArg (Subgroup.map f) ht
  rw [Subgroup.map_sup, MonoidHom.map_closure, Set.image_pair, Subgroup.map_top,
    MonoidHom.range_eq_top.mpr fs] at hg
  obtain ⟨a,ha,b,hb,h⟩ := adjust_pair (five_of_surjective five f fs)
    (generated_of_surjective gen f fs) _ hg
  obtain ⟨c,hc,rfl⟩ := Subgroup.mem_map.mp ha
  obtain ⟨d,hd,rfl⟩ := Subgroup.mem_map.mp hb
  have he : π (s*c) = π s := by rw [map_mul, show π c = 1 from (QuotientGroup.eq_one_iff _).mpr hc, mul_one]
  have he' : π (t*d) = π t := by rw [map_mul, show π d = 1 from (QuotientGroup.eq_one_iff _).mpr hd, mul_one]
  refine ⟨s*c,t*d,?_,he,he'⟩
  apply lift_subgroup five
  · rw [MonoidHom.map_closure, Set.image_pair, he, he']
    exact sur
  · have eq : (closure ({s*c,t*d} : Set B)).map f = ⊤ := by
      rwa [MonoidHom.map_closure, Set.image_pair, map_mul, map_mul]
    rw [← show f.ker = _root_.commutator B from Group.Abelianization.ker_of _,
      ← Subgroup.comap_map_eq, eq, Subgroup.comap_top]

end Burnside.FC

end Burnside5
