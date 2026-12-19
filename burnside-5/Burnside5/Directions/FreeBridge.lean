-- Burnside5/Directions/FreeBridge.lean
import Burnside5.Core.Short

namespace Burnside.FreeBridge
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

def target := Short.word (FreeGroup.of false) (FreeGroup.of true)

theorem word_iff_list :
    Short.word Free.x Free.y = 1 ↔ ∃ l : List (FreeGroup Bool), powers l = target := by
  change Short.word (Free.π (FreeGroup.of false)) (Free.π (FreeGroup.of true)) = 1 ↔
    target ∈ finiteProducts (FreeGroup Bool)
  rw [← Short.naturality,eq_relations]
  exact QuotientGroup.eq_one_iff _

/-- This direction can be used without the native rank computation. -/
theorem finite_of_list (l : List (FreeGroup Bool)) (h : powers l = target) :
    Finite Free.B := by
  have fin := Short.finite_of_zero Free.five (word_iff_list.mpr ⟨l,h⟩)
  rw [Free.generated] at fin
  exact Finite.of_surjective (⊤ : Subgroup Free.B).subtype
    (fun z => ⟨⟨z,mem_top z⟩,rfl⟩)

/-- A finite list in the actual free group. No nilpotent truncation is involved. -/
theorem finite_iff_list :
    Finite Free.B ↔ ∃ l : List (FreeGroup Bool), powers l = target := by
  exact Short.free_finite_iff.trans word_iff_list

end Burnside.FreeBridge
#print axioms Burnside.FreeBridge.eq_relations
#print axioms Burnside.FreeBridge.word_iff_list
#print axioms Burnside.FreeBridge.finite_of_list
#print axioms Burnside.FreeBridge.finite_iff_list
