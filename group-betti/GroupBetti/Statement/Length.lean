-- group-betti/GroupBetti/Statement/Length.lean
import Mathlib.Algebra.Group.Defs

noncomputable section
namespace GroupBetti.MW
variable {G : Type*} [Group G]

structure Length (len : G → ℕ) : Prop where
  one : len 1 = 0
  inv : ∀ a, len a⁻¹ = len a
  mul : ∀ a b, len (a*b) ≤ len a + len b

end GroupBetti.MW
