-- codex-8e3d · #665. The common fixed norm and the two kinds of reversal.
import Mathlib.Tactic.Group
import Mathlib.Algebra.Group.Equiv.Defs

namespace CommonFixedNorm
variable {G : Type*} [Group G]

def cj (a t : G) := t⁻¹ * a * t

/-- Slot i of the first generator and the reflection that inverts it.
Here u is y raised to the half index, so y^i = u^2. -/
theorem slotInversion (β : G ≃* G) (x u : G) (hx : β x = x⁻¹) (hu : β u = u⁻¹) :
    cj (β (x * (u ^ 2)⁻¹)) (u ^ 2)⁻¹ = (x * (u ^ 2)⁻¹)⁻¹ := by
  rw [map_mul, map_inv, map_pow, hx, hu]
  unfold cj
  group

theorem fixedTwist (β : G ≃* G) (u z : G) (hu : β u = u⁻¹) (hz : β z = z) :
    cj (β (cj z u⁻¹)) (u ^ 2)⁻¹ = cj z u⁻¹ := by
  unfold cj
  rw [map_mul, map_mul, map_inv, map_inv, hu, hz]
  group

/-- Cancellation for an arbitrary fixed position j in either reversal. -/
theorem observeAt (a b z w t r : G) (j : ℕ) :
    let V := fun z w => cj (a⁻¹ * cj a z) (a ^ j) * cj (b⁻¹ * cj b w) (b ^ j)
    let L := a ^ j * a
    let R := b ^ j
    let J := (b ^ j * b) * (a ^ j)⁻¹
    (t * L * V (z * t) (w * r) * R⁻¹ * r⁻¹) * (L * V z w * R⁻¹)⁻¹ =
      cj a z * (t * (cj r J)⁻¹) * (cj a z)⁻¹ := by
  dsimp only [cj]
  group

/-- D, E and d are inverted. Equality of the word and its reflection
would identify these two powers up to multiplication on both sides. -/
theorem obstruction (β : G ≃* G) (D E d : G) (r t : ℕ)
    (hD : β D = D⁻¹) (hE : β E = E⁻¹) (hd : β d = d⁻¹)
    (h : β (D ^ r * d * (E ^ t)⁻¹) = D ^ r * d * (E ^ t)⁻¹) :
    (D ^ r) ^ 2 = d⁻¹ * (E ^ t) ^ 2 * d⁻¹ := by
  rw [map_mul, map_mul, map_inv, map_pow, map_pow, hD, hE, hd, inv_pow, inv_pow] at h
  calc
    _ = D ^ r * (D ^ r * d * (E ^ t)⁻¹) * E ^ t * d⁻¹ := by rw [pow_two]; group
    _ = _ := by rw [← h, pow_two]; group

theorem defectProduct (ψ : G ≃* G) (t r : G) :
    t * (r * (ψ r)⁻¹) * t⁻¹ =
      (t * r * (ψ (t * r))⁻¹) * (t * (ψ t)⁻¹)⁻¹ := by
  rw [map_mul]
  group

#print axioms slotInversion
#print axioms fixedTwist
#print axioms observeAt
#print axioms obstruction
#print axioms defectProduct
end CommonFixedNorm
