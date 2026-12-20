import J2Orbit

namespace Burnside5.Burnside.J2Orbit
variable {G : Type*} [Group G]
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

/-- A conjugate with the exponents on the right chosen independently. -/
def factor (a b : G) (i : ℕ) (u : G) :=
  let g := (b^i)⁻¹ * a * u
  g * (a*b*a⁻¹*b⁻¹) * g⁻¹

/-- Exact error term before imposing b⁵ = 1. -/
theorem correction (a b : G) :
    factor a b 0 1 * factor a b 1 (b^2)⁻¹ * factor a b 2 b *
      factor a b 3 b⁻¹ * factor a b 4 (b^2) =
    J1Half.eval a b ImageComm.J2 * b * a * (b^5)⁻¹ * a⁻¹ * b⁻¹ * b^5 := by
  simp only [factor, ImageComm.J2, J1Half.eval_cons, J1Half.eval_nil, J1Half.val]
  group
  simp only [zpow_two, mul_assoc]

/-- The factorisation of J₂ requires only the relation b⁵ = 1. -/
theorem product (a b : G) (h : b^5 = 1) :
    term a b 0 * term a b 1 * term a b 2 * term a b 3 * term a b 4 =
      J1Half.eval a b ImageComm.J2 := by
  have t1 : (b^3)^1 = (b^2)⁻¹ := by
    rw [pow_one, eq_inv_iff_mul_eq_one, ← pow_add]
    exact h
  have t2 : (b^3)^2 = b := by
    rw [← pow_mul, show 3*2 = 5+1 by rfl, pow_succ, h, one_mul]
  have t3 : (b^3)^3 = b⁻¹ := by
    rw [← pow_mul, eq_inv_iff_mul_eq_one, ← pow_succ, show 3*3+1 = 5+5 by rfl, pow_add, h,
      one_mul]
  have t4 : (b^3)^4 = b^2 := by
    rw [← pow_mul, show 3*4 = 5+5+2 by rfl, pow_add, pow_add, h, one_mul, one_mul]
  change factor a b 0 ((b^3)^0) * factor a b 1 ((b^3)^1) * factor a b 2 ((b^3)^2) *
    factor a b 3 ((b^3)^3) * factor a b 4 ((b^3)^4) = _
  rw [pow_zero, t1, t2, t3, t4, correction, h]
  group

#print axioms correction
#print axioms product
end Burnside5.Burnside.J2Orbit
