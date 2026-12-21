-- codex-8e3d, #373
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Tactic.Group

/-!
Three short words generate every marked exponent-five pair.
The identification of the last two words as twisted images of
the first one is checked separately in EdgeWords.py.
-/
namespace EdgeAction

variable {G : Type*} [Group G]

def t (a b : G) := a * a * b * a⁻¹ * b⁻¹
def u (a b : G) := t a b * a⁻¹ * b⁻¹ * a * b⁻¹ * b⁻¹ * a * b * b * a * b⁻¹ * a⁻¹ * a⁻¹
def r (a b : G) := a * b * a * b * a * b⁻¹ * a⁻¹ * a⁻¹

theorem generate (five : ∀ z : G, z ^ 5 = 1) (a b : G) (H : Subgroup G)
    (ht : t a b ∈ H) (hu : u a b ∈ H) (hr : r a b ∈ H) : a ∈ H ∧ b ∈ H := by
  have sq : (b * a * b) ^ 2 ∈ H := by
    have e : (t a b)⁻¹ * r a b * u a b * t a b =
        b * a * (b ^ 5)⁻¹ * b * b * a * b := by
      unfold r u t
      group
    rw [five b, inv_one, mul_one, show b * a * b * b * a * b = (b * a * b) ^ 2 by simp only [pow_two, mul_assoc]] at e
    rw [← e]
    exact H.mul_mem (H.mul_mem (H.mul_mem (H.inv_mem ht) hr) hu) ht
  have six (z : G) : z ^ 6 = z := by rw [pow_succ, five z, one_mul]
  have hbab := H.pow_mem sq 3
  rw [← pow_mul, show 2 * 3 = 6 by rfl, six] at hbab
  have cub : (b * a) ^ 3 ∈ H := by
    rw [show (b * a) ^ 3 = b * a * b * r a b * t a b by
      unfold r t
      simp only [pow_succ, pow_zero]
      group]
    exact H.mul_mem (H.mul_mem hbab hr) ht
  have hba := H.pow_mem cub 2
  rw [← pow_mul, show 3 * 2 = 6 by rfl, six] at hba
  have hb : b ∈ H := by
    simpa only [inv_mul_cancel_left] using H.mul_mem (H.inv_mem hba) hbab
  exact ⟨by simpa only [inv_mul_cancel_left] using H.mul_mem (H.inv_mem hb) hba, hb⟩

#print axioms generate

end EdgeAction
