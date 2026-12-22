-- codex-8e3d, #597
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Tactic.Group

/-! Local word identities for first-step descent. -/
namespace AdianDescent

variable {G : Type*} [Group G]

def D (x y z : G) := x*y*z*x*z*y

theorem rotate (x y z : G) : x⁻¹ * D x y z * x = y*z*x*z*y*x := by
  unfold D
  group

theorem recover (x y z : G) :
    y⁻¹ * D y z x * (x*y*x) = (z*(x*y*x))^2 := by
  simp only [D, pow_two]
  group

theorem vanish (x y z : G) (h : D y z x = 1) (k : D z x y = 1) :
    Commute x (y*z) ∧ y*x*y⁻¹ = x⁻¹ * ((y*z)^2)⁻¹ := by
  have e : x*y*z*y*x*z = 1 := by rw [← rotate z x y, k]; simp
  have h₁ : (y*z*x)*(y*x*z) = 1 := by simpa only [D, mul_assoc] using h
  have h₂ : (x*(y*z))*(y*x*z) = 1 := by simpa only [mul_assoc] using e
  have hc : x*(y*z) = (y*z)*x := mul_right_cancel (h₂.trans h₁.symm)
  refine ⟨hc, ?_⟩
  have eq : y*x*y⁻¹ = (x*(y*z))⁻¹ * (y*z)⁻¹ := by
    have f : (x*(y*z))⁻¹ = y*x*z := by
      exact (inv_eq_of_mul_eq_one_right h₂)
    rw [f]
    group
  rw [eq, hc, pow_two]
  group

theorem collapse (x y : G) :
    1 * (x*y) * (y⁻¹*x⁻¹) = 1 ∧ y * y⁻¹ * 1 = 1 ∧
    (y⁻¹*x⁻¹) * x * y = 1 ∧ y⁻¹ * y * x = x ∧
    x * (y⁻¹*x⁻¹) * (x*y) = x ∧ (x*y) * 1 * y⁻¹ = x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> group

#print axioms rotate
#print axioms recover
#print axioms vanish
#print axioms collapse

end AdianDescent
