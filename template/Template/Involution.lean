import Mathlib.Algebra.Group.Basic
import Template.Statement

/-!
# Elements of a group of exponent two are their own inverses
-/

namespace Template

variable {G : Type*} [Group G]

/-- In a group of exponent two, every element is its own inverse. -/
theorem inv_eq_self (h : ExponentTwo G) (g : G) : g⁻¹ = g :=
  inv_eq_of_mul_eq_one_right (h g)

end Template
