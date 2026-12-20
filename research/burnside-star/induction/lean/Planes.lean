-- codex-2f29
import Norm
import Paths

/-! Local abelianizations for a fixed pair of characters. -/
namespace Star

variable {G : Type} [Group G] {D : Subgroup G} {E : Charge D k}

/-- Data on the group before killing the fifth powers. In the application
E is the logarithmic central coordinate of a Heisenberg lift, and the two
first coordinates are pulled back from the finite marking. -/
structure Chart (E : Charge D k) where
  K : Subgroup G
  X : Charge K k
  Y : Charge K k
  powers : ∀ q : G, q ^ 5 ∈ K
  xp : ∀ q : G, X.h (q ^ 5) = 0
  yp : ∀ q : G, Y.h (q ^ 5) = 0
  coord : ∀ {p q : G}, p ∈ K → q ∈ K →
    E.h (p * q) = E.h p + E.h q + 3 * (X.h p * Y.h q - Y.h p * X.h q)

namespace Chart

variable (C : Chart E)

/-- The test on the subgroup only mentions the first coordinates. -/
def line (S : Subgroup G) : Prop :=
  S ≤ C.K ∧ ∀ x ∈ S, ∀ y ∈ S, C.X.h x * C.Y.h y = C.Y.h x * C.X.h y

def restrict (S : Subgroup G) (h : C.line S) : Charge S k where
  h := E.h
  mul := by
    intro x y hx hy
    rw [C.coord (h.1 hx) (h.1 hy), h.2 x hx y hy, sub_self, mul_zero, add_zero]

theorem turn {p : G} (hp : p ∈ C.K) (q : G) : E.h (orbit p (q^5)) = E.h (q^5) := by
  have inv := C.K.inv_mem hp
  have h := C.coord hp inv
  have z : E.h 1 = 0 := by
    have e := E.mul D.one_mem D.one_mem
    rw [one_mul] at e
    exact (add_left_cancel (show E.h 1 + E.h 1 = E.h 1 + 0 by rw [← e, add_zero]))
  rw [mul_inv_cancel, z] at h
  rw [orbit, C.coord (C.K.mul_mem hp (C.powers q)) inv, C.coord hp (C.powers q),
    C.X.mul hp (C.powers q), C.Y.mul hp (C.powers q), C.xp, C.yp, add_zero, add_zero,
    mul_zero, mul_zero, sub_zero, mul_zero, add_zero]
  calc
    _ = E.h (q^5) + (E.h p + E.h p⁻¹ + 3 * (C.X.h p * C.Y.h p⁻¹ - C.Y.h p * C.X.h p⁻¹)) := by abel
    _ = E.h (q^5) := by rw [← h, add_zero]

end Chart
end Star
