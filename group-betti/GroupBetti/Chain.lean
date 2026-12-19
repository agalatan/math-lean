-- group-betti/GroupBetti/Chain.lean
import GroupBetti.BoundedExponent

noncomputable section
namespace GroupBetti.MW
variable {G I : Type*} [Group G]

/-- Variables 1..d, with an extra constant at each end. Positions in each
variable follow the positive orientation, including for negative letters. -/
structure Chain (P : I → ℕ → G) (A : Finset G) (n d : ℕ) where
  who : ℕ → I
  anchor : ℕ → G
  enter : ℕ → ℕ
  leave : ℕ → ℕ
  orient : ∀ i, 1 ≤ i → i ≤ d →
    (enter i = 0 ∧ leave i = n) ∨ (enter i = n ∧ leave i = 0)
  adj : ∀ i, 1 ≤ i → i < d → who i = who (i+1) → anchor i ≠ anchor (i+1)
  gap : ∀ i, i ≤ d →
    (if i = 0 then 1 else anchor i * P (who i) (leave i))⁻¹ *
    (if i+1 = d+1 then 1 else anchor (i+1) * P (who (i+1)) (enter (i+1))) ∈ A

namespace Chain
variable {P : I → ℕ → G} {A : Finset G} {n d : ℕ}
def vertex (C : Chain P A n d) (i j : ℕ) : G :=
  if i = 0 ∨ i = d + 1 then 1 else C.anchor i * P (C.who i) j
end Chain
end GroupBetti.MW
