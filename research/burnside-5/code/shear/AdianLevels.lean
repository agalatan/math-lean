-- codex-8e3d, #595
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Tactic.Group

/-! Local algebra of the two consecutive Adian levels, for an arbitrary
assignment to the six decorated letters. -/
namespace AdianLevels

variable {G : Type*} [Group G]

def cj (x y : G) := y⁻¹ * x * y

theorem gauge (a g c w : G) :
    (a * w⁻¹) * (w * g) * (c * w⁻¹) = a * g * c * w⁻¹ ∧
    (w * a) * (g * w⁻¹) * (w * c) = w * (a * g * c) ∧
    (a * w⁻¹) * (w * g) = a * g := by
  constructor
  · group
  · constructor <;> group

theorem middle (a b c d : G) :
    a * b * c = d ↔ b = a⁻¹ * d * c⁻¹ := by
  rw [← eq_mul_inv_iff_mul_eq, ← eq_inv_mul_iff_mul_eq]
  simp only [mul_assoc]

theorem recover (a b c f g h : G) :
    g = a⁻¹ * (a*g*c) * c⁻¹ ∧
    h = b⁻¹ * (b*h*a) * a⁻¹ ∧
    f = b⁻¹ * h⁻¹ * (h*b*f) ∧
    c = c*f*b * b⁻¹ * f⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> group

theorem upper (a b c : G) :
    (b⁻¹ * a⁻¹) * b * (c⁻¹ * b⁻¹) = 1 ↔ a * b^2 * c = b := by
  have e : b * (c⁻¹ * b⁻¹) * (b⁻¹ * a⁻¹) = b * (a * b^2 * c)⁻¹ := by
    simp only [pow_two]
    group
  rw [mul_assoc (b⁻¹ * a⁻¹), mul_eq_one_comm, e, mul_inv_eq_one, eq_comm]

theorem third (a b c : G) :
    a * b^2 * c = b ↔ c = (cj (a*b) b)⁻¹ := by
  rw [← eq_inv_mul_iff_mul_eq]
  have e : (a * b^2)⁻¹ * b = (cj (a*b) b)⁻¹ := by
    simp only [cj, pow_two]
    group
  rw [e]

theorem commuting (z b : G) :
    (cj z b)⁻¹ * (z * b⁻¹)^2 * b = z * b⁻¹ ↔ Commute z (cj z b) := by
  have e : (z * b⁻¹)^2 * b = z * cj z b * b⁻¹ := by
    simp only [cj, pow_two]
    group
  rw [mul_assoc, e, inv_mul_eq_iff_eq_mul, ← mul_assoc, mul_left_inj]
  rfl

theorem progression (z b : G) :
    b * ((cj z b)⁻¹)^2 * (z * b⁻¹) = (cj z b)⁻¹ ↔
      cj z b⁻¹ = z^2 * (cj z b)⁻¹ := by
  have e : b * ((cj z b)⁻¹)^2 * (z * b⁻¹) = (z^2)⁻¹ * cj z b⁻¹ := by
    simp only [cj, pow_two]
    group
  rw [e, inv_mul_eq_iff_eq_mul]

#print axioms gauge
#print axioms middle
#print axioms recover
#print axioms upper
#print axioms third
#print axioms commuting
#print axioms progression

end AdianLevels
