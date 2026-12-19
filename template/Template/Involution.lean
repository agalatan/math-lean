import Mathlib.Algebra.Group.Basic
import Template.Statement

/-!
# Exponent two means: every element is its own inverse
-/

namespace Template

variable {G : Type*} [Group G]

/-- In a group of exponent two, every element is its own inverse. -/
theorem inv_eq_self (h : ExponentTwo G) (g : G) : g⁻¹ = g :=
  inv_eq_of_mul_eq_one_right (h g)

/-- Conversely, a group in which every element is its own inverse has exponent two. -/
theorem exponentTwo_of_inv_eq_self (h : ∀ g : G, g⁻¹ = g) : ExponentTwo G := by
  intro g
  calc g * g = g⁻¹ * g := by rw [h g]
    _ = 1 := inv_mul_cancel g

/-- A group has exponent two exactly when every element is its own inverse. -/
theorem exponentTwo_iff_inv_eq_self : ExponentTwo G ↔ ∀ g : G, g⁻¹ = g :=
  ⟨inv_eq_self, exponentTwo_of_inv_eq_self⟩

end Template
