-- burnside-5/Burnside5/Core/CenteredProduct.lean
import Burnside5.Core.Centered

namespace Burnside5

/-! The opposite product of translates is a centered Engel relation
after an invertible change of marking. -/
namespace Burnside.Fibonacci
open Subgroup
variable {G : Type*} [Group G] {x y : G}

theorem centered_product_iff (x y : G) :
    Centered.D x⁻¹ (y*x⁻¹) = 1 ↔ Commute x (cj x y⁻¹ * cj x y) := by
  have E : cm (cm x⁻¹ (y*x⁻¹)⁻¹) (y*x⁻¹) = cj x y⁻¹ * cj x y * x⁻¹ * x⁻¹ := by
    unfold cm cj
    group
  rw [Centered.D,Triangle.cm_one_iff,E]
  constructor
  · intro h
    have h1 := h.inv_right.symm
    rw [inv_inv] at h1
    have H := h1.mul_right (Commute.refl x) |>.mul_right (Commute.refl x)
    simpa using H
  · intro h
    exact ((h.symm.inv_right.mul_left (Commute.refl x⁻¹)).mul_left (Commute.refl x⁻¹))

theorem centered_marking (gen : closure ({x,y} : Set G) = ⊤) :
    closure ({x⁻¹,y*x⁻¹} : Set G) = ⊤ := by
  let L := closure ({x⁻¹,y*x⁻¹} : Set G)
  have hx : x ∈ L := L.inv_mem_iff.mp (subset_closure (by simp))
  have hy : y ∈ L := by
    have h : y*x⁻¹ ∈ L := subset_closure (by simp)
    simpa using L.mul_mem h hx
  have le : closure ({x,y} : Set G) ≤ L :=
    (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨hx,hy⟩)
  rw [gen] at le
  exact top_unique le

theorem centered_class_four_marked (h : Five G)
    (gen : closure ({x,y} : Set G) = ⊤)
    (adj : Commute x (cj x (y^4) * cj x y)) :
    (⊤ : Subgroup G).lowerCentralSeries 4 = ⊥ := by
  have e : y^4 = y⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ,h])
  rw [e] at adj
  exact Centered.class_four h (centered_marking gen) ((centered_product_iff x y).mpr adj)

theorem centered_product_class_four (h : Five G)
    (adj : Commute x (cj x (y^4) * cj x y)) :
    (closure ({x,y} : Set G)).lowerCentralSeries 4 = ⊥ := by
  let L := closure ({x,y} : Set G)
  let a : L := ⟨x,subset_closure (by simp)⟩
  let b : L := ⟨y,subset_closure (by simp)⟩
  have gen : closure ({a,b} : Set L) = ⊤ := by
    apply map_subtype_inj.mp
    rw [MonoidHom.map_closure,Set.image_pair,Subgroup.map_top,range_subtype]
    rfl
  have q := centered_class_four_marked (G := L)
    (fun z => Subtype.ext (h z.val)) gen (Subtype.ext adj.eq)
  have E := congrArg (Subgroup.map L.subtype) q
  rw [map_lowerCentralSeries,Subgroup.map_top,range_subtype,Subgroup.map_bot] at E
  exact E

theorem finite_of_centered_product (h : Five G)
    (adj : Commute x (cj x (y^4) * cj x y)) :
    Finite (closure ({x,y} : Set G)) := by
  let L := closure ({x,y} : Set G)
  let a : L := ⟨x,subset_closure (by simp)⟩
  let b : L := ⟨y,subset_closure (by simp)⟩
  have gen : closure ({a,b} : Set L) = ⊤ := by
    apply map_subtype_inj.mp
    rw [MonoidHom.map_closure,Set.image_pair,Subgroup.map_top,range_subtype]
    rfl
  have : Group.FG L := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have hL : Five L := fun z => Subtype.ext (h z.val)
  have hi := PC.lower_finite_index hL 4
  rw [centered_class_four_marked hL gen (Subtype.ext adj.eq)] at hi
  exact (finite_iff_finite_and_finiteIndex (⊥ : Subgroup L)).mpr ⟨inferInstance,hi⟩

end Burnside.Fibonacci

end Burnside5
