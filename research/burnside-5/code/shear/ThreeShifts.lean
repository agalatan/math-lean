-- codex-8e3d, #141
import Mathlib.Tactic.Group
import Mathlib.Algebra.Group.Commute.Basic

/-! Algebra used to pass from three shifted edges to a triple stabilizer. -/
namespace BurnsideThreeShifts

variable {G : Type*} [Group G]

def cj (a b : G) := b⁻¹ * a * b
def shift (Y a t : G) := Y⁻¹ * (a * t)^2

/-- Here u is a power of a, and the next factor is a*u. -/
theorem ratio (Y a t u : G) (ha : Commute a u) :
    (shift Y a t)⁻¹ * shift Y (a*u) t =
    cj (cj (cj u t) t * cj u t) (cj a t) := by
  simp only [shift, cj, pow_two]
  group
  rw [mul_assoc _ a u, ha.eq, ← mul_assoc _ u a]

theorem second (Y a t u : G) :
    (shift Y (a*u) t)⁻¹ * shift Y (a*u*u) t =
    cj ((shift Y a t)⁻¹ * shift Y (a*u) t) (cj u t) := by
  simp only [shift, cj, pow_two]
  group

theorem three (Y a t u z : G) (ha : Commute a u) (h₀ : Commute z (shift Y a t))
    (h₁ : Commute z (shift Y (a*u) t)) (h₂ : Commute z (shift Y (a*u*u) t)) :
    let x := cj (cj (cj u t) t * cj u t) (cj a t)
    Commute z x ∧ Commute z (cj x (cj u t)) := by
  dsimp only
  rw [← ratio Y a t u ha, ← second]
  exact ⟨h₀.inv_right.mul_right h₁, h₁.inv_right.mul_right h₂⟩

/-- The two evaluations agree on x and its neighbouring translates. -/
theorem triple (x y z : G) (p : Commute z x) (q : Commute z (cj x y)) :
    cj x (y*z)⁻¹ = cj x y⁻¹ ∧ cj x (y*z) = cj x y := by
  constructor
  · rw [cj, inv_inv, mul_inv_rev, mul_assoc y, p.eq, cj]
    group
  · rw [show cj x (y*z) = cj (cj x y) z by unfold cj; group]
    change z⁻¹ * cj x y * z = _
    rw [mul_assoc, ← q.eq]
    group

/-- If the evaluations agree on a word and its translate, z commutes
with the value of the translate. -/
theorem lift_step (w y z : G) (h : cj w (y*z) = cj w y) : Commute z (cj w y) := by
  rw [show cj w (y*z) = cj (cj w y) z by unfold cj; group] at h
  change z⁻¹ * cj w y * z = cj w y at h
  rw [mul_assoc, inv_mul_eq_iff_eq_mul] at h
  exact h.symm

#print axioms ratio
#print axioms second
#print axioms three
#print axioms triple
#print axioms lift_step

end BurnsideThreeShifts
