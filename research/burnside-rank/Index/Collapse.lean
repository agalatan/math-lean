import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Group

/-!
codex-2f29. A finite-index obstruction. This calculation takes the
short representatives as input, independently of the tree lemma.
-/
namespace Wheel125.Collapse

variable {G : Type*} [Group G]

/-- Collect the conjugates around zero, using only two steps on each side. -/
theorem balanced (q u : G) :
    (q * u)^5 =
    q * (u * q * u⁻¹) * (u^2 * q * (u^2)⁻¹) *
    u^5 * ((u^2)⁻¹ * q * u^2) * (u⁻¹ * q * u) := by
  simp only [pow_succ, pow_zero, one_mul]
  group

/-- In a based fifth-power problem take Q at the small radius, S the ball
of short representatives and W at the larger radius. -/
theorem all_fifths (Q W : Subgroup G) (S : Set G)
    (reps : ∀ w : G, ∃ q ∈ Q, ∃ u ∈ S, w = q * u)
    (short : ∀ u ∈ S, u^5 ∈ W)
    (price : ∀ q ∈ Q, ∀ u ∈ S,
      q ∈ W ∧ u * q * u⁻¹ ∈ W ∧ u^2 * q * (u^2)⁻¹ ∈ W ∧
      (u^2)⁻¹ * q * u^2 ∈ W ∧ u⁻¹ * q * u ∈ W) :
    ∀ w : G, w^5 ∈ W := by
  intro w
  obtain ⟨q,hq,u,hu,rfl⟩ := reps w
  obtain ⟨a,b,c,d,e⟩ := price q hq u hu
  rw [balanced]
  exact W.mul_mem (W.mul_mem (W.mul_mem (W.mul_mem (W.mul_mem a b) c) (short u hu)) d) e

/-- Every conjugating position has its own short representative.
This costs n + 2R, even when the conjugating word is long. -/
theorem short_transport (Q W : Subgroup G) (S : Set G)
    (reps : ∀ w : G, ∃ q ∈ Q, ∃ u ∈ S, w = q * u)
    (le : Q ≤ W)
    (localMove : ∀ q ∈ Q, ∀ u ∈ S, u * q * u⁻¹ ∈ W)
    (q : G) (hq : q ∈ Q) (w : G) : w * q * w⁻¹ ∈ W := by
  obtain ⟨p,hp,u,hu,rfl⟩ := reps w
  have he : p * u * q * (p * u)⁻¹ = p * (u * q * u⁻¹) * p⁻¹ := by group
  rw [he]
  exact W.mul_mem (W.mul_mem (le hp) (localMove q hq u hu)) (W.inv_mem (le hp))

theorem collapse (Q W : Subgroup G) (S : Set G)
    (reps : ∀ w : G, ∃ q ∈ Q, ∃ u ∈ S, w = q * u)
    (le : Q ≤ W)
    (short : ∀ u ∈ S, u^5 ∈ W)
    (localMove : ∀ q ∈ Q, ∀ u ∈ S, u * q * u⁻¹ ∈ W) :
    ∀ w : G, w^5 ∈ W := by
  apply all_fifths Q W S reps short
  intro q hq u _
  have move := short_transport Q W S reps le localMove q hq
  have left := move ((u^2)⁻¹)
  have last := move u⁻¹
  rw [inv_inv] at left last
  exact ⟨le hq,move u,move (u^2),left,last⟩

#print axioms collapse
end Wheel125.Collapse
