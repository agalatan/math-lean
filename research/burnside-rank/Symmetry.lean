import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-!
Symmetry extension for the based filtration. Use G equal to the kernel
of the marked restricted projection. The integral character on that
kernel and its values on the short powers are external inputs.
-/
namespace Wheel125.Symmetry
variable {G : Type*} [Group G]

/-- Close the short list under internal powers and inversion symmetries. -/
def admitted (S : Set G) (c : G → ℤ) (x : G) : Prop :=
  x ∈ S ∨ (∃ y : G, x = y^5) ∨ ∃ e : G ≃* G, (∀ y, c (e y) = c y) ∧
    ∃ k : G, e x = k * x⁻¹ * k⁻¹

def relators (S : Set G) (c : G → ℤ) : Set G :=
  {z | ∃ k x : G, admitted S c x ∧ z = k * x * k⁻¹}

theorem obstruction (S : Set G) (c : G → ℤ)
    (mul : ∀ x y, c (x*y) = c x + c y)
    (short : ∀ x ∈ S, c x = 0) (H : G) (sep : c H = 1) :
    H ∉ Subgroup.closure (relators S c) := by
  have one : c 1 = 0 := by
    exact add_right_cancel (show c 1 + c 1 = 0 + c 1 by rw [← mul, one_mul, zero_add])
  have inv (x : G) : c x⁻¹ = -c x := by
    apply eq_neg_of_add_eq_zero_left
    rw [← mul, inv_mul_cancel, one]
  have conj (k x : G) : c (k*x*k⁻¹) = c x := by
    rw [mul, mul, inv]
    abel
  let K : Subgroup G :=
    { carrier := {x | (c x : ZMod 5) = 0}
      one_mem' := by simp [one]
      mul_mem' := fun {x y} hx hy => by
        change (c (x*y) : ZMod 5) = 0
        rw [mul, Int.cast_add, show (c x : ZMod 5) = 0 from hx,
          show (c y : ZMod 5) = 0 from hy, add_zero]
      inv_mem' := fun {x} hx => by
        change (c x⁻¹ : ZMod 5) = 0
        rw [inv, Int.cast_neg, show (c x : ZMod 5) = 0 from hx, neg_zero] }
  have sub : Subgroup.closure (relators S c) ≤ K := by
    apply (Subgroup.closure_le _).mpr
    rintro z ⟨k,x,hx,rfl⟩
    change (c (k*x*k⁻¹) : ZMod 5) = 0
    rw [conj]
    rcases hx with hx | ⟨y,rfl⟩ | ⟨e,he,t,ht⟩
    · rw [short x hx, Int.cast_zero]
    · have h : c (y^5) = 5 * c y := by
        rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_one, mul, mul, mul, mul]
        omega
      rw [h,Int.cast_mul,show ((5 : ℤ) : ZMod 5) = 0 by decide,zero_mul]
    · have h := he x
      rw [ht,conj,inv] at h
      rw [show c x = 0 by omega, Int.cast_zero]
  intro hx
  have h : (c H : ZMod 5) = 0 := sub hx
  rw [sep, Int.cast_one] at h
  exact (by decide : (1 : ZMod 5) ≠ 0) h

#print axioms obstruction
end Wheel125.Symmetry
