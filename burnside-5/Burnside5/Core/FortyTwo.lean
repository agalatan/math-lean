-- Burnside5/Core/FortyTwo.lean
import Burnside5.Core.Reversal

/-! The free-group target, including internal normal generation. -/
namespace Burnside.FortyTwo
open Subgroup Residual Reversal

def letters := "YXyXYxxyXXYxxyXYXyxYxyXYXyxxYXXyxxYXyXYxyx"
variable {G : Type*} [Group G] {x y : G}

def word (x y : G) : G := (letters.toList.map (Short.letter x y)).prod

theorem spelling : letters.toList.length = 42 ∧
    Short.valid (letters.toList ++ letters.toList) = true := by
  constructor <;> rfl

def r (a b : G) := a*b⁻¹*a⁻¹*b⁻¹*a⁻¹*b*a⁻¹*b*a*b*a*b⁻¹

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem expansion (x y : G) : word x y = r (cm y x) (cj (cm y x) x) := by
  have e : word x y = List.prod
    [y⁻¹,x⁻¹,y,x⁻¹,y⁻¹,x,x,y,x⁻¹,x⁻¹,y⁻¹,x,x,y,
     x⁻¹,y⁻¹,x⁻¹,y,x,y⁻¹,x,y,x⁻¹,y⁻¹,x⁻¹,y,x,x,
     y⁻¹,x⁻¹,x⁻¹,y,x,x,y⁻¹,x⁻¹,y,x⁻¹,y⁻¹,x,y,x] := by rfl
  rw [e]
  simp only [List.prod_cons,List.prod_nil,r,cm,cj]
  group

theorem naturality {H : Type*} [Group H] (f : G →* H) (x y : G) :
    f (word x y) = word (f x) (f y) := by
  rw [expansion, expansion]
  simp only [r,cm,cj,map_mul,map_inv]

theorem to_rev (a d : G) : r a (a*d) = 1 ↔ Rev a d := by
  let b := a*d
  let p := b*a⁻¹*b*a*b*a*b⁻¹
  have e : r a (a*d) = (a⁻¹*p)⁻¹ *
      ((a*d*a*a*d*d)*(d*d*a*a*d*a)⁻¹)⁻¹ * (a⁻¹*p) := by
    unfold r p b
    group
  rw [e, mul_eq_one_iff_eq_inv, mul_eq_left, inv_eq_one, mul_inv_eq_one]
  rfl

theorem commutation (a b : G) :
    r a b = 1 ↔ Commute (a*b*a) (b⁻¹*a*b⁻¹) := by
  let u := a*b*a
  let v := b⁻¹*a*b⁻¹
  let p := u*b⁻¹
  have e : r a b = p⁻¹ * ((u*v)*(v*u)⁻¹) * p := by
    unfold r p u v
    group
  rw [e, mul_eq_one_iff_eq_inv, mul_eq_left, mul_inv_eq_one]
  rfl

theorem zero_iff (x y : G) : word x y = 1 ↔ Rev (cm y x) (cm (cm y x) x) := by
  rw [expansion,← to_rev]
  simp only [cm, mul_inv_cancel_left]

theorem finite_of_zero (h : Five G) (hz : word x y = 1) :
    Finite (closure ({x,y} : Set G)) :=
  finite_of_rev h ((zero_iff x y).mp hz)

section Small
variable {H : Type} [Group H] {u v : H}

theorem finite_word [Finite H] (h : Five H) (x y : H) : word x y = 1 :=
  (zero_iff x y).mpr (rev_finite h x y)


theorem pair_iff (h : Five H) (x y : H) :
    Finite (closure ({x,y} : Set H)) ↔ word x y = 1 := by
  refine ⟨fun hf => ?_,finite_of_zero h⟩
  let A := closure ({x,y} : Set H)
  let a : A := ⟨x,subset_closure (by simp)⟩
  let b : A := ⟨y,subset_closure (by simp)⟩
  have ha : Five A := fun g => Subtype.ext (h g.val)
  have e := congrArg A.subtype (finite_word ha a b)
  rw [naturality,map_one] at e
  exact e

theorem mem (h : Five H) (x y : H) : word x y ∈ K H := by
  apply mem_K_iff_normal.mpr
  intro N _ _
  let f := QuotientGroup.mk' N
  have hf := five_of_surjective h f (QuotientGroup.mk'_surjective N)
  have e := finite_word hf (f x) (f y)
  rw [← naturality] at e
  exact (QuotientGroup.eq_one_iff _).mp e

theorem quotient (h : Five G) (gen : closure ({x,y} : Set G) = ⊤) :
    Finite (G ⧸ normalClosure ({word x y} : Set G)) := by
  let L := normalClosure ({word x y} : Set G)
  let q := QuotientGroup.mk' L
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective L
  have hz : word (q x) (q y) = 1 := by
    rw [← naturality]
    exact (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_singleton _))
  have fin := finite_of_zero (five_of_surjective h q sur) hz
  rw [generated_of_surjective gen q sur] at fin
  exact Finite.of_surjective (⊤ : Subgroup (G ⧸ L)).subtype
    (fun z => ⟨⟨z,mem_top z⟩,rfl⟩)

theorem ordinary (h : Five H) (gen : closure ({u,v} : Set H) = ⊤) :
    normalClosure ({word u v} : Set H) = K H := by
  have := finiteIndex_iff_finite_quotient.mpr (quotient h gen)
  exact le_antisymm (normalClosure_le_normal (Set.singleton_subset_iff.mpr (mem h u v)))
    (K_le _)

theorem internal (h : Five H) (gen : closure ({u,v} : Set H) = ⊤) :
    normalClosure ({⟨word u v,mem h u v⟩} : Set (K H)) = ⊤ := by
  have : Group.FG H := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have := (PC.residual_bound_of_step PC.step h gen).1
  exact (JI.single_relation h _).mp (quotient h gen)

theorem free_ordinary :
    normalClosure ({word Free.x Free.y} : Set Free.B) = K Free.B :=
  ordinary Free.five Free.generated

theorem free_internal :
    normalClosure ({⟨word Free.x Free.y,mem Free.five Free.x Free.y⟩} :
      Set (K Free.B)) = ⊤ :=
  internal Free.five Free.generated

theorem free_finite_iff :
    Finite Free.B ↔ word Free.x Free.y = 1 := by
  refine ⟨fun _ => finite_word Free.five _ _, fun hz => ?_⟩
  have fin := finite_of_zero Free.five hz
  rw [Free.generated] at fin
  exact Finite.of_surjective (⊤ : Subgroup Free.B).subtype
    (fun z => ⟨⟨z,mem_top z⟩,rfl⟩)

end Small

variable {H : Type} [Group H]
theorem reversal_iff (h : Five H) (x y : H) :
    Finite (closure ({x,y} : Set H)) ↔ Rev (cm y x) (cm (cm y x) x) :=
  (pair_iff h x y).trans (zero_iff x y)
end Burnside.FortyTwo
namespace Burnside.Power42
open Subgroup

variable {G : Type*} [Group G]

def powers (l : List G) : G := (l.map (fun x => x^5)).prod

def finiteProducts (G : Type*) [Group G] : Subgroup G where
  carrier := {g | ∃ l : List G, powers l = g}
  one_mem' := ⟨[], rfl⟩
  mul_mem' := by
    rintro a b ⟨l,rfl⟩ ⟨m,rfl⟩
    exact ⟨l ++ m,by simp [powers]⟩
  inv_mem' := by
    rintro a ⟨l,rfl⟩
    refine ⟨(l.map fun x => x⁻¹).reverse, ?_⟩
    induction l with
    | nil => simp [powers]
    | cons x l ih =>
      simp only [powers, List.map_cons, List.reverse_cons, List.map_append,
        List.prod_append, List.map_nil, List.prod_nil, mul_one, mul_inv_rev,
        List.prod_cons, inv_pow] at *
      rw [ih]

instance normal (G : Type*) [Group G] : (finiteProducts G).Normal where
  conj_mem := by
    rintro a ⟨l,rfl⟩ g
    refine ⟨l.map (fun x => g*x*g⁻¹), ?_⟩
    induction l with
    | nil => simp [powers]
    | cons x l ih =>
      have h : (g*x*g⁻¹)^5 = g*x^5*g⁻¹ := by simp only [pow_succ, pow_zero, mul_assoc, inv_mul_cancel_left, one_mul]
      simp only [powers, List.map_cons, List.prod_cons] at *
      rw [h,ih]
      group

theorem eq_relations : finiteProducts (FreeGroup Bool) = Free.relations := by
  apply le_antisymm
  · rintro a ⟨l,rfl⟩
    induction l with
    | nil => exact one_mem _
    | cons x l ih =>
      exact mul_mem (subset_normalClosure (show x ^ 5 ∈ Set.range (fun w : FreeGroup Bool =>
        w ^ 5) from ⟨x, rfl⟩)) ih
  · apply normalClosure_le_normal
    rintro _ ⟨x,rfl⟩
    exact ⟨[x], by simp [powers]⟩

def target := FortyTwo.word (FreeGroup.of false) (FreeGroup.of true)

theorem word_iff_list :
    FortyTwo.word Free.x Free.y = 1 ↔ ∃ l : List (FreeGroup Bool), powers l = target := by
  change FortyTwo.word (Free.π (FreeGroup.of false)) (Free.π (FreeGroup.of true)) = 1 ↔
    target ∈ finiteProducts (FreeGroup Bool)
  rw [← FortyTwo.naturality,eq_relations]
  exact QuotientGroup.eq_one_iff _

/-- A list equality in the free group implies finiteness. -/
theorem finite_of_list (l : List (FreeGroup Bool)) (h : powers l = target) :
    Finite Free.B := by
  have fin := FortyTwo.finite_of_zero Free.five (word_iff_list.mpr ⟨l,h⟩)
  rw [Free.generated] at fin
  exact Finite.of_surjective (⊤ : Subgroup Free.B).subtype
    (fun z => ⟨⟨z,mem_top z⟩,rfl⟩)

/-- A finite list in the actual free group. No nilpotent truncation is involved. -/
theorem finite_iff_list :
    Finite Free.B ↔ ∃ l : List (FreeGroup Bool), powers l = target := by
  exact FortyTwo.free_finite_iff.trans word_iff_list

end Burnside.Power42
#print axioms Burnside.Power42.eq_relations
#print axioms Burnside.Power42.word_iff_list
#print axioms Burnside.Power42.finite_of_list
#print axioms Burnside.Power42.finite_iff_list
#print axioms Burnside.FortyTwo.free_internal
#print axioms Burnside.FortyTwo.reversal_iff
#print axioms Burnside.Reversal.products
