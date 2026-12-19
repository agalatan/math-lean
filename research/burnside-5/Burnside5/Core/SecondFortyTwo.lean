-- burnside-5/Burnside5/Core/SecondFortyTwo.lean
import Burnside5.Core.FortyTwo

namespace Burnside5.Burnside.SecondFortyTwo
open PC Reversal Subgroup Residual

private def p : W := [2,2,3]
private def d : W := [5]
private def step (w : W) := (pcMul w p).drop 3
private def first := step d
private def second := step first
private def third := step second

set_option maxHeartbeats 13000000 in
set_option maxRecDepth 16384 in
theorem products :
    entry 2 1 = [3] ∧ entry 3 2 = [5] ∧
    pcMul d p = p ++ first ∧ pcMul first p = p ++ second ∧
    pcMul second p = p ++ third ∧
    pcMul second [5,5] = pcMul (pcMul third third) first := by decide +kernel

variable {G : Type*} [Group G]

def letters := "xYxyXYXXyXXYXXyXYxyxYXyXYxyxxYxxyxxYxyXYXy"

def word (x y : G) : G := (letters.toList.map (Short.letter x y)).prod

theorem spelling : letters.toList.length = 42 ∧
    Short.valid (letters.toList ++ letters.toList) = true := by
  constructor <;> rfl

theorem expansion (x y : G) :
    word x y = FortyTwo.r (x*cj x y) (cj (x*cj x y) x) := by
  have e : word x y = List.prod
    [x,y⁻¹,x,y,x⁻¹,y⁻¹,x⁻¹,x⁻¹,y,x⁻¹,x⁻¹,y⁻¹,x⁻¹,x⁻¹,y,x⁻¹,y⁻¹,x,y,x,
     y⁻¹,x⁻¹,y,x⁻¹,y⁻¹,x,y,x,x,y⁻¹,x,x,y,x,x,y⁻¹,x,y,x⁻¹,y⁻¹,
     x⁻¹,y] := by rfl
  rw [e]
  simp only [List.prod_cons,List.prod_nil,FortyTwo.r,cj]
  group

theorem naturality {H : Type*} [Group H] (u : G →* H) (x y : G) :
    u (word x y) = word (u x) (u y) := by
  rw [expansion,expansion]
  simp only [FortyTwo.r,cj,map_inv,map_mul]

private theorem as_rev (x y : G) :
    word x y = 1 ↔ Rev (x*cj x y) (cm (x*cj x y) x) := by
  rw [expansion,← FortyTwo.to_rev]
  simp only [cm,mul_inv_cancel_left]

private theorem suffices_rev (h : Five G) {s t : G} (e : Rev s (cm s t)) :
    Finite (closure ({s,t} : Set G)) := by
  apply (Single.adjacent h s t).mp
  let L := closure ({s,cj s t} : Set G)
  let a : L := ⟨s,subset_closure (by simp)⟩
  let b : L := ⟨cj s t,subset_closure (by simp)⟩
  have gen : closure ({a,b} : Set L) = ⊤ := by
    apply map_subtype_inj.mp
    rw [MonoidHom.map_closure,Set.image_insert_eq,Set.image_singleton,Subgroup.map_top,
      range_subtype]
    rfl
  apply Axis.finite (fun z : L => Subtype.ext (h z.val)) gen (i := true)
  have he : Rev a (a⁻¹*b) := Subtype.ext e
  simpa only [mul_inv_cancel_left] using (axis a (a⁻¹*b)).mpr he

private theorem finite_word {H : Type} [Group H] [Finite H] (h : Five H) (x y : H) :
    word x y = 1 := by
  obtain ⟨g,rfl,rfl,_,_,m⟩ := PC.Good.of_finite PC.step H h y x
  obtain ⟨b,c,u,v,w,l⟩ := products
  have b' := m 2 1 (by decide)
  have c' := m 3 2 (by decide)
  rw [b,vcons,show value g [] = 1 from rfl,mul_one] at b'
  rw [c,vcons,show value g [] = 1 from rfl,mul_one] at c'
  have pp : g 2*cj (g 2) (g 1) = value g p := by
    simp only [p,vcons,show value g [] = 1 by rfl,mul_one,← b',cm,mul_inv_cancel_left]
  have dd : cm (value g p) (g 2) = value g d := by
    simp only [p,d,vcons,show value g [] = 1 by rfl,mul_one,← c',cm,cj]
    group
  have shift (s r : W) (hs : pcMul s p = p ++ r) :
      value g r = cj (value g s) (value g p) := by
    have e := congrArg (value g) hs
    rw [pcMul_ok h m,vcat] at e
    unfold cj
    rw [mul_assoc, e,inv_mul_cancel_left]
  have L := congrArg (value g) l
  have twice : value g [5,5] = value g d * value g d := vcat g d d
  rw [pcMul_ok h m,pcMul_ok h m,pcMul_ok h m,twice,shift _ _ w,shift _ _ v,shift _ _ u] at L
  rw [as_rev,pp,dd]
  have e := congrArg ((value g p)^3 * ·) L
  unfold cj at e
  unfold Rev
  convert e using 1 <;> group

theorem pair_iff {H : Type} [Group H] (h : Five H) (x y : H) :
    Finite (closure ({x,y} : Set H)) ↔ word x y = 1 := by
  constructor
  · intro fin
    let A := closure ({x,y} : Set H)
    let a : A := ⟨x,subset_closure (by simp)⟩
    let b : A := ⟨y,subset_closure (by simp)⟩
    have e := congrArg A.subtype (finite_word (H := A) (fun u => Subtype.ext (h u.val)) a b)
    rw [naturality,map_one] at e
    exact e
  · intro zero
    have fin := suffices_rev h ((as_rev x y).mp zero)
    apply (Single.adjacent h x y).mp
    let L := closure ({x*cj x y,x} : Set H)
    have hx : x ∈ L := subset_closure (by simp)
    have hp : x*cj x y ∈ L := subset_closure (by simp)
    have le : closure ({x,cj x y} : Set H) ≤ L := by
      apply (closure_le _).mpr
      exact Set.pair_subset_iff.mpr ⟨hx,by simpa using L.mul_mem (L.inv_mem hx) hp⟩
    exact Finite.of_injective _ (Subgroup.inclusion_injective le)

open Power42

/-- An exact alternative in the free group on two generators. -/
theorem finite_iff_list :
    Finite Free.B ↔ ∃ l : List (FreeGroup Bool),
      powers l = word (FreeGroup.of false) (FreeGroup.of true) := by
  have e : Finite Free.B ↔ word Free.x Free.y = 1 := by
    rw [← pair_iff Free.five,Free.generated]
    exact ⟨fun _ => inferInstance,fun _ => Finite.of_surjective (⊤ : Subgroup Free.B).subtype
      (fun z => ⟨⟨z,mem_top z⟩,rfl⟩)⟩
  rw [e]
  change word (Free.π (FreeGroup.of false)) (Free.π (FreeGroup.of true)) = 1 ↔
    word (FreeGroup.of false) (FreeGroup.of true) ∈ finiteProducts (FreeGroup Bool)
  rw [← naturality,eq_relations]
  exact QuotientGroup.eq_one_iff _

end Burnside5.Burnside.SecondFortyTwo
