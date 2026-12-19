-- group-betti/GroupBetti/Burnside/Conjugation.lean
import GroupBetti.Statement.Hilbert

/-! # Averaging and expansion for the conjugation action -/

noncomputable section

namespace GroupBetti.Burnside
open Finset
variable {G : Type*} [Group G] [DecidableEq G]

def conjWalk (S : Finset G) (f : G → ℝ) (y : G) : ℝ :=
  (∑ s ∈ S, f (s⁻¹*y*s))/S.card

def conjSet (S A : Finset G) : Finset G :=
  S.biUnion fun s => A.image fun g => s*g*s⁻¹

def ConjExpands (S : Finset G) (P : G → Prop) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ A : Finset G, (∀ a ∈ A, P a) →
    (1+ε) * (A.card : ℝ) ≤ ((conjSet S A).card : ℝ)

end GroupBetti.Burnside

end
