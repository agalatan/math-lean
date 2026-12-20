-- codex-2f29
import Flip
namespace Burnside5.Burnside.Last
open Subgroup Residual FortyTwo
variable {G : Type*} [Group G]

def near (x y : G) : G := r (cm y x) (cm (cm y x) x)

theorem change_input (x y : G) :
    word x y = r (cm y x) (cm y x * cm (cm y x) x) := by
  rw [expansion]
  simp only [cm, mul_inv_cancel_left]

theorem r_natural {H : Type*} [Group H] (f : G →* H) (a b : G) :
    f (r a b) = r (f a) (f b) := by simp only [r, map_mul, map_inv]

theorem r_finite (h : Five G) {a b : G}
    (gen : closure ({a,b} : Set G) = ⊤)
    (hu : r a b ∈ center G) : Finite G := by
  let q := QuotientGroup.mk' (center G)
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective _
  have e : r (q a) (q b) = 1 := by
    rw [← r_natural]
    exact (QuotientGroup.eq_one_iff _).mpr hu
  have E : Axis.w true (q a) (q b) = 1 := by
    have H := (Reversal.axis (q a) ((q a)⁻¹ * q b)).trans
      (to_rev (q a) ((q a)⁻¹ * q b)).symm
    rw [mul_inv_cancel_left] at H
    exact H.mpr e
  have fq := Axis.finite (five_of_surjective h q sur) (generated_of_surjective gen q sur) E
  have hi := finiteIndex_iff_finite_quotient.mpr fq
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  let : CommGroup (center G) := Group.commGroupOfCenterEqTop
    (center_eq_top_iff.mpr inferInstance)
  have fc : Finite (center G) := CommGroup.finite_of_fg_isMulTorsion _
    ((torsion_of_five h).subgroup _)
  exact (finite_iff_finite_and_finiteIndex _).mpr ⟨fc,hi⟩

theorem finite_of_commuting_r (h : Five G) {a b : G}
    (ha : Commute (r a b) a) (hb : Commute (r a b) b) :
    Finite (closure ({a,b} : Set G)) := by
  let S := closure ({a,b} : Set G)
  let u : S := ⟨a,subset_closure (by simp)⟩
  let v : S := ⟨b,subset_closure (by simp)⟩
  have gen : closure ({u,v} : Set S) = ⊤ := by
    apply Subgroup.map_injective S.subtype_injective
    rw [MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton, Subgroup.map_top,
      Subgroup.range_subtype]
    rfl
  apply r_finite (fun g : S => Subtype.ext (h g.val)) gen
  rw [← centralizer_univ, ← coe_top, ← gen, centralizer_closure]
  apply mem_centralizer_iff.mpr
  intro t ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
  rcases ht with rfl | rfl
  · exact S.subtype_injective (by rw [map_mul,map_mul,r_natural]; exact ha.symm.eq)
  · exact S.subtype_injective (by rw [map_mul,map_mul,r_natural]; exact hb.symm.eq)

theorem finite_of_near (h : Five G) {x y : G}
    (hp : Commute (near x y) (cm y x)) (hd : Commute (near x y) (cm (cm y x) x)) :
    Finite (closure ({x,y} : Set G)) := by
  let p := cm y x
  have f := finite_of_commuting_r (a := p) (b := cm p x) h hp hd
  rw [Set.pair_comm p (cm p x),
    show closure ({cm p x,p} : Set G) = closure ({p,cj p x} : Set G) from
      Fibonacci.stage_succ p x 0, Single.adjacent h] at f
  rw [Set.pair_comm x y]
  exact (Engel.step h y x).mp f

#print axioms change_input
#print axioms r_finite
#print axioms finite_of_near
#print axioms finite_of_one
end Burnside5.Burnside.Last
