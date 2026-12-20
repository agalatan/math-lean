-- codex-2f29. The minus twist as a recurrence on three neighboring conjugates.
import TwistTest

namespace Burnside5.Burnside.TwistCase
open Subgroup TwistRow Residual InfinitePermAndTwistRow
variable {G : Type*} [Group G]

def base (a u : G) := u⁻¹ * a
def X (a u : G) := cj (base a u) a
def C (a u : G) := cj (X a u) a
def Y (a u : G) := cj ((X a u)^2) (C a u)
def B (a u : G) := (C a u)⁻¹ * X a u * (base a u)⁻¹ * X a u

theorem spell (a u : G) : B a u = cj (cm a (cj a u)) (X a u) := by
  unfold B C X base cm cj
  group

theorem recover (a u : G) :
    base a u = X a u * (B a u)⁻¹ * (C a u)⁻¹ * X a u := by unfold B; group

theorem minus_iff (h : Five G) (a u : G) :
    Twist a u 3 ↔ cj (B a u) (Y a u) * B a u = cj (B a u) (X a u)⁻¹ := by
  let E := cm a (cj a u)
  have f (v : G) : (v^3)⁻¹ = v^2 := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add]
    exact h v
  have g : u^2 * a * (a^3)⁻¹ = E⁻¹ * X a u * Y a u := by
    rw [f, ← f u]
    unfold E Y C X base cm cj
    simp only [pow_succ, pow_zero, one_mul]
    group
  have t : a⁻¹ * u⁻¹ * (a^3)⁻¹ = X a u := by
    rw [f]
    unfold X base cj
    rw [pow_two]
    group
  have eq : cj E (E⁻¹ * X a u * Y a u) = cj (cj E (X a u)) (Y a u) := by
    unfold cj
    group
  rw [twist_iff h]
  change cj E _ * cj E _ = E ↔ _
  rw [g,t,eq,spell,show cj (cj (cm a (cj a u)) (X a u)) (X a u)⁻¹ = E by
    unfold E cj; group]

theorem minus_finite (h : Five G) (a u : G) (ht : Twist a u 3) :
    Finite (closure ({a,u} : Set G)) ↔ B a u = 1 := by
  rw [TwistRow.finite_pair_iff h a u 3 ht,spell,← Triangle.cm_one_iff]
  generalize cm a (cj a u) = q
  simp [cj, mul_eq_one_iff_eq_inv]

end Burnside5.Burnside.TwistCase
