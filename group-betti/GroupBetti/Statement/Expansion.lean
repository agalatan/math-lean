-- group-betti/GroupBetti/Statement/Expansion.lean
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Basic.Real.Basic

/-! # The expansion criterion and the two decay regimes -/
noncomputable section
namespace GroupBetti.Hilbert
open scoped Pointwise
variable {G : Type*} [Group G] [DecidableEq G]

def Expands (S : Finset G) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ A : Finset G, (1+ε) * (A.card : ℝ) ≤ ((S * A).card : ℝ)

end GroupBetti.Hilbert

namespace GroupBetti.MW
open scoped Classical

/-- Nonamenability in the finite-set Følner formulation. -/
def Nonamenable (G : Type*) [Group G] [DecidableEq G] : Prop :=
  ∃ S : Finset G, Hilbert.Expands S

def theta (G : Type*) [Group G] [DecidableEq G] : ℝ :=
  if Nonamenable G then 1 else 1/3

end GroupBetti.MW
