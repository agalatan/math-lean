-- burnside-5/Burnside5/Transport/Detector.lean
import Burnside5.Transport.Calc
import Burnside5.Core.Centered

namespace Burnside.Transport
open Subgroup Residual Engel Edge
variable {G : Type} [Group G] {x y : G}

def short (x y : G) :=
  let b := cj x y
  b*x*b⁻¹*x⁻¹*b*x⁻¹*x⁻¹*b⁻¹*x⁻¹*b*x*b⁻¹

theorem short_eq (x y : G) : short x y = x^2 * actor x y * x⁻¹*x⁻¹*x⁻¹*x⁻¹ := by
  simp only [short,actor,seq,cm,cj,pow_two]
  group

theorem translate (g : G) : g ∈ L x y ↔ cj g y ∈ H x y := by
  constructor
  · intro hm
    have e := image_mem (inn y) hm
    rw [ev,ev,ev,show cj (prev x y) y = x by unfold prev cj; group,Set.pair_comm] at e
    exact e
  · intro hm
    have e := image_mem (inn y⁻¹) hm
    rw [ev,ev,ev,show cj (cj g y) y⁻¹ = g by unfold cj; group,
        show cj (cj x y) y⁻¹ = x by unfold cj; group,Set.pair_comm] at e
    exact e

theorem brmem {a b : G} {S : Subgroup G} (ha : a ∈ S) (hb : b ∈ S) : cm a b ∈ S :=
  S.mul_mem (S.inv_mem ha) (S.mul_mem (S.mul_mem (S.inv_mem hb) ha) hb)

theorem mem_of_formula {z : G} (hm : cm (cj z y) x ∈ H x y) :
    cj (prev x y) z ∈ L x y := by
  apply (translate _).mpr
  have hx : x ∈ H x y := subset_closure (by simp)
  have he := (H x y).mul_mem hx ((H x y).inv_mem hm)
  rwa [show x*(cm (cj z y) x)⁻¹ = cj (cj (prev x y) z) y by unfold prev cm cj; group] at he

theorem finite_members [Finite G] (h : Five G) (x y : G) :
    cj (prev x y) (actor x y) ∈ L x y ∧
    cj (prev x y) (seq y x 4) ∈ L x y := by
  obtain ⟨p,q⟩ := collected h x y
  let S := H x y
  have c := inside x y 0
  have d := inside x y 1
  have e := inside x y 2
  have hb := brmem (brmem e d) c
  have hc := brmem (brmem e c) d
  have hm := brmem (brmem e c) c
  have hd := brmem hm c
  constructor
  · apply mem_of_formula
    rw [p]
    exact S.mul_mem (S.mul_mem (S.mul_mem (S.pow_mem hm 3) (S.pow_mem hb 3)) (S.pow_mem hc 4)) hd
  · apply mem_of_formula
    rw [q]
    exact S.mul_mem (S.mul_mem (S.mul_mem hm (S.pow_mem hb 3)) hc) (S.pow_mem hd 3)

theorem centered_finite (h : Five G) {s t : G} (he : Centered.D s t = 1) :
    Finite (closure ({s,t} : Set G)) := by
  let S := closure ({s,t} : Set G)
  let a : S := ⟨s,subset_closure (by simp)⟩
  let b : S := ⟨t,subset_closure (by simp)⟩
  have g : closure ({a,b} : Set S) = ⊤ := by
    apply Subgroup.map_injective S.subtype_injective
    rw [MonoidHom.map_closure,Set.image_pair,Subgroup.map_top,range_subtype]
    rfl
  have : Group.FG S := Group.fg_iff.mpr ⟨_,g,by simp⟩
  have hs : Five S := fun u => Subtype.ext (h u.val)
  have v := Centered.class_four hs g (Subtype.ext he)
  have hi := PC.lower_finite_index hs 4
  rw [v] at hi
  exact (finite_iff_finite_and_finiteIndex (⊥ : Subgroup S)).mpr ⟨inferInstance,hi⟩

theorem detect (h : Five G) (he : cm (actor x y) x = 1) :
    Finite (closure ({x,y} : Set G)) := by
  let d := seq y x 2
  let t := d⁻¹*x^2
  have hz : Centered.D x t = 1 := by
    have ep : cm x t⁻¹ = (seq y x 3)⁻¹ := by
      change cm x (d⁻¹*x^2)⁻¹ = (cm d x)⁻¹
      rw [pow_two]; unfold cm cj; group
    rw [Centered.D,ep]
    exact he
  have fin := centered_finite h hz
  let S := closure ({x,t} : Set G)
  have hx : x ∈ S := subset_closure (by simp)
  have ht : t ∈ S := subset_closure (by simp)
  have hd : d ∈ S := by
    have e := S.mul_mem (S.pow_mem hx 2) (S.inv_mem ht)
    rwa [show x^2*t⁻¹ = d by unfold t; group] at e
  have sub : closure ({d,x} : Set G) ≤ S := (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨hd,hx⟩)
  rw [Set.pair_comm]
  apply (Engel.iterate h y x 2).mp
  exact Finite.of_injective _ (Subgroup.inclusion_injective sub)

theorem detect_fc (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (e : cm (actor x y) x ∈ FC.radical G) : Finite G := by
  obtain ⟨N,hn,hf,hm⟩ := e
  let q := QuotientGroup.mk' N
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective _
  have g := generated_of_surjective gen q sur
  have z : cm (actor (q x) (q y)) (q x) = 1 := by
    have r : q (cm (actor x y) x) = 1 := (QuotientGroup.eq_one_iff _).mpr hm
    simpa only [actor,cm,cj,map_mul,map_inv,map_pow,Engel.naturality] using r
  have f := detect (five_of_surjective h q sur) z
  rw [g] at f
  have : Finite (G ⧸ N) := Finite.of_surjective (⊤ : Subgroup (G ⧸ N)).subtype
    (fun z => ⟨⟨z,mem_top z⟩,rfl⟩)
  have := finiteIndex_iff_finite_quotient.mpr this
  have nz := mul_ne_zero (Nat.card_pos (α:=N)).ne' N.index_ne_zero
  rw [Subgroup.card_mul_index] at nz
  exact Nat.finite_of_card_ne_zero nz

theorem actor_in (x y : G) : actor x y ∈ H x y := by
  let S := H x y
  have hx : x ∈ S := subset_closure (by simp)
  exact brmem (S.inv_mem (inside x y 2)) (S.mul_mem (S.inv_mem (inside x y 1)) (S.pow_mem hx 2))

theorem actor_iff (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (sh : Shears x y) : Finite G ↔ cj (prev x y) (actor x y) ∈ L x y :=
  ⟨fun _ => (finite_members h x y).1,
   fun e => detect_fc h gen (central_mod_fc h gen sh (actor_in x y) (in_follows e))⟩

theorem fourth_iff (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (sh : Shears x y) : Finite G ↔ cj (prev x y) (seq y x 4) ∈ L x y :=
  ⟨fun _ => (finite_members h x y).2,finite_from_mem h gen sh 3⟩

theorem slide_mem (sh : Shears x y) {z : G} (hz : z ∈ H x y)
    (e : cj (prev x y) z ∈ L x y) (k l : ℤ) :
    cj (prev x y) (x^k*z*x^l) ∈ L x y := by
  obtain ⟨f,fx,fy⟩ := sh (-k)
  have ft : f (cj x y) = cj x y := by
    rw [show f (cj x y) = cj (f x) (f y) by simp [cj],fx,fy,fix1]
  have fp : f (prev x y) = cj (prev x y) (x^k) := by
    simp only [prev,cj,map_mul,map_inv,fx,fy,twist]
    group
  let S := L x y
  have hx : x ∈ S := subset_closure (by simp)
  have hp : prev x y ∈ S := subset_closure (by simp)
  have hs : f (prev x y) ∈ S := by
    rw [fp]
    exact S.mul_mem (S.mul_mem (S.inv_mem (S.zpow_mem hx k)) hp) (S.zpow_mem hx k)
  have m := image_mem f e
  rw [fx] at m
  have s : closure ({x,f (prev x y)} : Set G) ≤ S :=
    (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨hx,hs⟩)
  have g := s m
  rw [show f (cj (prev x y) z) = cj (f (prev x y)) (f z) by simp [cj],
      Edge.mapped f fx ft hz,fp,act] at g
  rw [← act]
  exact S.mul_mem (S.mul_mem (S.inv_mem (S.zpow_mem hx l)) g) (S.zpow_mem hx l)

theorem short_iff (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (sh : Shears x y) : Finite G ↔ cj (prev x y) (short x y) ∈ L x y := by
  rw [actor_iff h gen sh]
  have eq : short x y = x^(2:ℤ)*actor x y*x^(-4:ℤ) := by rw [short_eq]; group
  constructor
  · intro hm
    rw [eq]
    exact slide_mem sh (actor_in _ _) hm 2 (-4)
  · intro hm
    have hx : x ∈ H x y := subset_closure (by simp)
    have hz : short x y ∈ H x y := by
      rw [eq]
      exact (H x y).mul_mem ((H x y).mul_mem ((H x y).zpow_mem hx _) (actor_in _ _))
        ((H x y).zpow_mem hx _)
    have r := slide_mem sh hz hm (-2) 4
    rwa [show x^(-2:ℤ)*short x y*x^(4:ℤ) = actor x y by rw [eq]; group] at r

theorem free_short :
    Finite Free.B ↔ cj (prev Free.x Free.y) (short Free.x Free.y) ∈ L Free.x Free.y :=
  short_iff Free.five Free.generated freeShears

theorem free_fourth :
    Finite Free.B ↔ cj (prev Free.x Free.y) (seq Free.y Free.x 4) ∈ L Free.x Free.y :=
  fourth_iff Free.five Free.generated freeShears

end Burnside.Transport

#print axioms Burnside.Transport.free_short
#print axioms Burnside.Transport.free_fourth
