import Mathlib.Algebra.Group.Defs

/-!
# The statement

Definitions only. A reader checks here what the project claims, without reading a proof.
-/

namespace Template

/-- Every element of the group squares to the identity. -/
def ExponentTwo (G : Type*) [Group G] : Prop :=
  ∀ g : G, g * g = 1

/-- Any two elements of the group commute. -/
def Commutative (G : Type*) [Group G] : Prop :=
  ∀ a b : G, a * b = b * a

end Template
