-- burnside-5/Burnside5/Transport/Adjusted.lean
import Burnside5.Transport.WProducts

namespace Burnside.Transport
open Subgroup Residual Engel Edge Direct
variable {G : Type} [Group G] {x y : G}

def adjusted (x y : G) := cm (seq y x 3)⁻¹ ((seq y x 2)⁻¹*x)
def core (x y : G) :=
  let a := x
  let b := cj x y
  b*a*b⁻¹*a⁻¹*b*a⁻¹*b⁻¹*a*b*a⁻¹*b⁻¹*a⁻¹*b*a*b⁻¹
def wordOne (a b : G) := a⁻¹*b*b*a⁻¹*b⁻¹*b⁻¹*a⁻¹*b*b*a⁻¹*b⁻¹*a⁻¹*b⁻¹*b⁻¹*a⁻¹*a⁻¹*b⁻¹*a⁻¹*a⁻¹*b*b
theorem core_eq (x y : G) : core x y = x^2 * adjusted x y * x⁻¹*x⁻¹*x⁻¹ := by
  simp only [core,adjusted,seq,cm,cj,pow_two]
  group

theorem detectOne (h : Five G) (he : cm (adjusted x y) x = 1) :
    Finite (closure ({x,y} : Set G)) := by
  let d := seq y x 2
  let t := d⁻¹*x
  have hz : Centered.D x t = 1 := by
    have ep : cm x t⁻¹ = (seq y x 3)⁻¹ := by
      change cm x (d⁻¹*x)⁻¹ = (cm d x)⁻¹
      unfold cm cj; group
    rw [Centered.D,ep]
    exact he
  have fin := centered_finite h hz
  let S := closure ({x,t} : Set G)
  have hx : x ∈ S := subset_closure (by simp)
  have ht : t ∈ S := subset_closure (by simp)
  have hd : d ∈ S := by
    have e := S.mul_mem hx (S.inv_mem ht)
    rwa [show x*t⁻¹ = d by unfold t; group] at e
  have sub : closure ({d,x} : Set G) ≤ S := (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨hd,hx⟩)
  rw [Set.pair_comm]
  apply (Engel.iterate h y x 2).mp
  exact Finite.of_injective _ (Subgroup.inclusion_injective sub)

theorem detectOne_fc (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (e : cm (adjusted x y) x ∈ FC.radical G) : Finite G := by
  obtain ⟨N,hn,hf,hm⟩ := e
  let q := QuotientGroup.mk' N
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective _
  have g := generated_of_surjective gen q sur
  have z : cm (adjusted (q x) (q y)) (q x) = 1 := by
    have r : q (cm (adjusted x y) x) = 1 := (QuotientGroup.eq_one_iff _).mpr hm
    simpa only [adjusted,cm,cj,map_mul,map_inv,map_pow,Engel.naturality] using r
  have f := detectOne (five_of_surjective h q sur) z
  rw [g] at f
  have : Finite (G ⧸ N) := Finite.of_surjective (⊤ : Subgroup (G ⧸ N)).subtype
    (fun z => ⟨⟨z,mem_top z⟩,rfl⟩)
  have := finiteIndex_iff_finite_quotient.mpr this
  have nz := mul_ne_zero (Nat.card_pos (α:=N)).ne' N.index_ne_zero
  rw [Subgroup.card_mul_index] at nz
  exact Nat.finite_of_card_ne_zero nz

theorem adjusted_in (x y : G) : adjusted x y ∈ H x y := by
  let S := H x y
  have hx : x ∈ S := subset_closure (by simp)
  exact brmem (S.inv_mem (inside x y 2)) (S.mul_mem (S.inv_mem (inside x y 1)) hx)


theorem core_implies (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (sh : Shears x y) (hm : cj (prev x y) (core x y) ∈ L x y) : Finite G := by
  have eq : core x y = x^(2:ℤ)*adjusted x y*x^(-3:ℤ) := by rw [core_eq]; group
  have hx : x ∈ H x y := subset_closure (by simp)
  have hz : core x y ∈ H x y := by
    rw [eq]
    exact (H x y).mul_mem ((H x y).mul_mem ((H x y).zpow_mem hx _) (adjusted_in _ _))
      ((H x y).zpow_mem hx _)
  have e := slide_mem sh hz hm (-2) 3
  rw [show x^(-2:ℤ)*core x y*x^(3:ℤ) = adjusted x y by rw [eq]; group] at e
  exact detectOne_fc h gen (central_mod_fc h gen sh (adjusted_in x y) (in_follows e))

namespace Adjusted
def letterCodes : List ℕ := [4,1,2,3,4,3,2,1,4,1,2,1,4,3,2,3,4,1,2,1,4,3,2,1,4,1,2,3,4,3,2,2,1,4,4,1,2,1,4,3,2,3,4,1,2,3,4,3,2,1,4,1,2,3,4,3,2,3,4,1,2,1,4,3,2,3,3,2,1,1,4,1,2,1,1,4,1,1,2,1,4,1,2,1,4,3,3,2,1,4,1,1,2,1,4,3,3,2,1,4]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem expandOne (g : ℕ → G) :
    (letterCodes.map (decode g)).prod =
      cj (prev (g 1) (g 2)) (core (g 1) (g 2)) *
      (wordOne (prev (g 1) (g 2)) (g 1))⁻¹ := by
  have e : (letterCodes.map (decode g)).prod =
      List.prod [(g 2)⁻¹,g 1,g 2,(g 1)⁻¹,(g 2)⁻¹,(g 1)⁻¹,g 2,g 1,(g 2)⁻¹,g 1,g 2,g 1,(g 2)⁻¹,(g 1)⁻¹,g 2,(g 1)⁻¹,(g 2)⁻¹,g 1,g 2,g 1,(g 2)⁻¹,(g 1)⁻¹,g 2,g 1,(g 2)⁻¹,g 1,g 2,(g 1)⁻¹,(g 2)⁻¹,(g 1)⁻¹,g 2,g 2,g 1,(g 2)⁻¹,(g 2)⁻¹,g 1,g 2,g 1,(g 2)⁻¹,(g 1)⁻¹,g 2,(g 1)⁻¹,(g 2)⁻¹,g 1,g 2,(g 1)⁻¹,(g 2)⁻¹,(g 1)⁻¹,g 2,g 1,(g 2)⁻¹,g 1,g 2,(g 1)⁻¹,(g 2)⁻¹,(g 1)⁻¹,g 2,(g 1)⁻¹,(g 2)⁻¹,g 1,g 2,g 1,(g 2)⁻¹,(g 1)⁻¹,g 2,(g 1)⁻¹,(g 1)⁻¹,g 2,g 1,g 1,(g 2)⁻¹,g 1,g 2,g 1,g 1,(g 2)⁻¹,g 1,g 1,g 2,g 1,(g 2)⁻¹,g 1,g 2,g 1,(g 2)⁻¹,(g 1)⁻¹,(g 1)⁻¹,g 2,g 1,(g 2)⁻¹,g 1,g 1,g 2,g 1,(g 2)⁻¹,(g 1)⁻¹,(g 1)⁻¹,g 2,g 1,(g 2)⁻¹] := by rfl
  rw [e]
  simp only [List.prod_cons,List.prod_nil,prev,core,wordOne,cj]
  simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left,
    mul_one]

set_option maxRecDepth 65536 in
theorem pc_one : evaluate [] (letterCodes.flatMap enc) = [] := by native_decide

end Adjusted
open Adjusted

theorem finiteOne [Finite G] (h : Five G) (x y : G) :
    cj (prev x y) (core x y) = wordOne (prev x y) x := by
  obtain ⟨g,rfl,rfl,_,_,m⟩ := PC.Good.of_finite PC.step G h x y
  have e := congrArg (PC.value g) pc_one
  rw [evaluate_ok h m,decode_ok h,expandOne,show PC.value g [] = 1 by rfl,one_mul] at e
  exact mul_inv_eq_one.mp e

theorem wordOne_mem (x y : G) : wordOne (prev x y) x ∈ L x y := by
  have h₁ : x ∈ L x y := subset_closure (by simp)
  have h₂ : prev x y ∈ L x y := subset_closure (by simp)
  unfold wordOne
  repeat' first | exact h₁ | exact h₂ | apply (L x y).inv_mem | apply (L x y).mul_mem


theorem freeOne : Finite Free.B ↔
    cj (prev Free.x Free.y) (core Free.x Free.y) = wordOne (prev Free.x Free.y) Free.x := by
  constructor
  · intro h
    exact finiteOne Free.five _ _
  · intro h
    exact core_implies Free.five Free.generated freeShears (h.symm ▸ wordOne_mem _ _)

/-- Literal transporter defectOne, with uppercase inverse letters. -/
def letters100 :=
  "YxyXYXyxYxyxYXyXYxyxYXyxYxyXYXyyxYYxyxYXyXYxyXYXyxYxyXYXyXYxyxYXyXXyxxYxyxxYxxyxYxyxYXXyxYxxyxYXXyxY"

set_option maxRecDepth 8192 in
theorem length100 : letters100.toList.length = 100 ∧
    Short.valid (letters100.toList ++ letters100.toList) = true := by
  constructor <;> rfl

variable {G : Type} [Group G]

def defectOne (x y : G) : G := cj (prev x y) (core x y) * (wordOne (prev x y) x)⁻¹

set_option maxRecDepth 8192 in
theorem literalOne (x y : G) :
    (letters100.toList.map (Short.letter x y)).prod = defectOne x y := by
  let g : ℕ → G := fun n => if n = 1 then x else y
  have e : letters100.toList.map (Short.letter x y) = Adjusted.letterCodes.map (Direct.decode g) := by rfl
  rw [e, Adjusted.expandOne]
  rfl

theorem map_defectOne {H : Type} [Group H] (f : G →* H) (x y : G) :
    f (defectOne x y) = defectOne (f x) (f y) := by
  simp only [defectOne, core, prev, wordOne, cj, map_mul, map_inv]

def oneTarget := defectOne (FreeGroup.of false) (FreeGroup.of true)

theorem freeOne_products : Finite Free.B ↔
    ∃ l : List (FreeGroup Bool), Power42.powers l = oneTarget := by
  rw [freeOne, ← mul_inv_eq_one]
  change defectOne (Free.π (FreeGroup.of false)) (Free.π (FreeGroup.of true)) = 1 ↔
    oneTarget ∈ Power42.finiteProducts (FreeGroup Bool)
  rw [← map_defectOne, Power42.eq_relations]
  exact QuotientGroup.eq_one_iff _

end Burnside.Transport

#print axioms Burnside.Transport.literalOne
#print axioms Burnside.Transport.freeOne_products
