-- codex-8e3d, #578
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Group

/-! Local algebra for the shifted Adian pair. The external partner and
commuting-shift theorems are used in the paper argument. -/
namespace AdianShift

variable {G : Type*} [Group G]

def cj (a b : G) : G := b⁻¹ * a * b
def edge (a b : G) := a⁻¹ * cj a (b^2)
def first (a b : G) := b * a^2
def second (a b : G) := a * b * a^2 * b
def step (a y : G) := (y^2)⁻¹ * a
def seed (a b : G) := (b^2)⁻¹ * a

theorem recover (five : ∀ g : G, g^5 = 1) (a b : G) :
    ((a⁻¹ * second a b * a^2)^3) * (a^2)⁻¹ = b := by
  calc
    _ = (b * a^2)^5 * b := by
      simp only [second, pow_succ, pow_zero]
      group
    _ = b := by rw [five, one_mul]

theorem partners (five : ∀ g : G, g^5 = 1) (a b : G) :
    first a b = cj (seed a b) (b^2) * seed a b ∧
    edge a b = (seed a b)⁻¹ * cj (seed a b) (b^2) := by
  constructor
  · calc
      _ = (b^5) * (cj (seed a b) (b^2) * seed a b) := by
        simp only [first, seed, cj, pow_succ, pow_zero]
        group
      _ = _ := by rw [five, one_mul]
  · unfold seed edge cj
    group

theorem extract (five : ∀ g : G, g^5 = 1) (a b : G) :
    (first a b * edge a b)^3 * (edge a b)⁻¹ = seed a b := by
  obtain ⟨p,q⟩ := partners five a b
  rw [p, q]
  generalize cj (seed a b) (b^2) = w
  calc
    _ = w^5 * seed a b := by
      simp only [pow_succ, pow_zero]
      group
    _ = _ := by rw [five, one_mul]

theorem shared (a y : G) (h : Commute (edge a (cj a y)) (step a y)) :
    cj (edge a (cj a y)) (step a y)⁻¹ = edge a (cj a y) := by
  rw [cj, inv_inv, ← h.eq, mul_assoc, mul_inv_cancel, mul_one]

theorem row (a y : G) :
    cj (first a (cj a y)) (step a y)⁻¹ =
      cj a (y^2) * cj a (y^3) * cj a (y^2) := by
  unfold first step cj
  group

theorem signs (a y : G) :
    cj (second a⁻¹ (cj a⁻¹ y)) a⁻¹ = (second a (cj a y))⁻¹ ∧
    cj (first a⁻¹ (cj a⁻¹ y)) (step a⁻¹ y)⁻¹ =
      (cj (first a (cj a y)) (step a y)⁻¹)⁻¹ := by
  constructor <;> simp only [first, second, step, cj] <;> group

#print axioms recover
#print axioms partners
#print axioms extract
#print axioms shared
#print axioms row
#print axioms signs

end AdianShift
