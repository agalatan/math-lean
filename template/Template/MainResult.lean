import Template.Involution

/-!
# The theorem
-/

namespace Template

variable {G : Type*} [Group G]

/-- A group in which every element squares to the identity is commutative:
`a * b = (a * b)⁻¹ = b⁻¹ * a⁻¹ = b * a`. -/
theorem commutative_of_exponentTwo (h : ExponentTwo G) : Commutative G := by
  intro a b
  calc a * b = (a * b)⁻¹ := (inv_eq_self h (a * b)).symm
    _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
    _ = b * a := by rw [inv_eq_self h b, inv_eq_self h a]

end Template
