-- Burnside5/Core/Free.lean
import Burnside5.Core.Residual
import Mathlib.GroupTheory.FreeGroup.Basic

namespace Burnside5

/-!
The actual free Burnside group B(2,5).
The two generators of the free group are indexed by false and true.
No assumption on finiteness enters the construction or its universal property.
-/
namespace Burnside.Free

open Subgroup

/-- All fifth powers, with normal closure taken in the free group. -/
def relations : Subgroup (FreeGroup Bool) :=
  normalClosure (Set.range fun w : FreeGroup Bool => w ^ 5)

instance relations_normal : relations.Normal := by
  unfold relations
  infer_instance

abbrev B := FreeGroup Bool ⧸ relations

def π : FreeGroup Bool →* B := QuotientGroup.mk' relations

def x : B := π (FreeGroup.of false)
def y : B := π (FreeGroup.of true)

theorem five : Five B := by
  intro u
  obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective relations u
  rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact subset_normalClosure ⟨v, rfl⟩

theorem generated : closure ({x, y} : Set B) = ⊤ := by
  have ep : π '' (Set.range (FreeGroup.of : Bool → FreeGroup Bool)) = {x, y} := by
    ext z
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      cases k
      · exact Or.inl rfl
      · exact Or.inr rfl
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl)
      · exact ⟨_, ⟨false, rfl⟩, rfl⟩
      · exact ⟨_, ⟨true, rfl⟩, rfl⟩
  rw [← ep, ← MonoidHom.map_closure, FreeGroup.closure_range_of, Subgroup.map_top]
  exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)

instance fg : Group.FG B :=
  Group.fg_iff.mpr ⟨_, generated, by simp⟩

variable {G : Type*} [Group G]

private def raw (u v : G) : FreeGroup Bool →* G :=
  FreeGroup.lift fun b => cond b v u

private theorem relations_le_ker (h : Five G) (u v : G) :
    relations ≤ (raw u v).ker := by
  apply normalClosure_le_normal
  rintro _ ⟨w, rfl⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow, h]

/-- Every pair in a group of exponent dividing five admits an evaluation. -/
def lift (h : Five G) (u v : G) : B →* G :=
  QuotientGroup.lift relations (raw u v) (relations_le_ker h u v)

@[simp] theorem lift_x (h : Five G) (u v : G) : lift h u v x = u := by
  change raw u v (FreeGroup.of false) = u
  rw [raw, FreeGroup.lift_apply_of]
  rfl

@[simp] theorem lift_y (h : Five G) (u v : G) : lift h u v y = v := by
  change raw u v (FreeGroup.of true) = v
  rw [raw, FreeGroup.lift_apply_of]
  rfl

theorem hom_ext {f g : B →* G} (hx : f x = g x) (hy : f y = g y) : f = g := by
  apply MonoidHom.eq_of_eqOn_dense generated
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl
  · exact hx
  · exact hy

theorem universal (h : Five G) (u v : G) :
    ∃! f : B →* G, f x = u ∧ f y = v := by
  refine ⟨lift h u v, ⟨lift_x h u v, lift_y h u v⟩, ?_⟩
  exact fun _ e => hom_ext (e.1.trans (lift_x h u v).symm)
    (e.2.trans (lift_y h u v).symm)

theorem range_lift (h : Five G) (u v : G) :
    (lift h u v).range = closure ({u, v} : Set G) := by
  rw [← Subgroup.map_top, ← generated, MonoidHom.map_closure, Set.image_pair, lift_x, lift_y]

/-- An endomorphism is determined by the two substituted words. -/
abbrev subst (u v : B) : B →* B := lift five u v

private theorem pow_six (a : B) : a^6 = a := by
  rw [pow_succ, five, one_mul]

def swap : B ≃* B :=
  (subst y x).toMulEquiv (subst y x)
    (by apply hom_ext <;> simp [subst]) (by apply hom_ext <;> simp [subst])

def shear : B ≃* B :=
  (subst x (x*y)).toMulEquiv (subst x (x⁻¹*y))
    (by apply hom_ext <;> simp [subst]) (by apply hom_ext <;> simp [subst])

def invertX : B ≃* B :=
  (subst x⁻¹ y).toMulEquiv (subst x⁻¹ y)
    (by apply hom_ext <;> simp [subst]) (by apply hom_ext <;> simp [subst])

def rho : B ≃* B :=
  (subst (x^2) y).toMulEquiv (subst (x^3) y)
    (by apply hom_ext <;> simp [subst, ← pow_mul]; exact pow_six _)
    (by apply hom_ext <;> simp [subst, ← pow_mul]; exact pow_six _)

@[simp] theorem swap_x : swap x = y := lift_x five y x
@[simp] theorem swap_y : swap y = x := lift_y five y x
@[simp] theorem shear_x : shear x = x := lift_x five x (x*y)
@[simp] theorem shear_y : shear y = x * y := lift_y five x (x*y)
@[simp] theorem invertX_x : invertX x = x⁻¹ := lift_x five x⁻¹ y
@[simp] theorem invertX_y : invertX y = y := lift_y five x⁻¹ y
@[simp] theorem rho_x : rho x = x^2 := by simp [rho, subst]
@[simp] theorem rho_y : rho y = y := lift_y five (x^2) y

theorem free : ∀ a b : B, ∃ f : B →* B, f x = a ∧ f y = b :=
  fun a b => (universal five a b).exists

end Burnside.Free

end Burnside5
