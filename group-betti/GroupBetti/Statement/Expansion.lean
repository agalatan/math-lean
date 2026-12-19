-- group-betti/GroupBetti/Statement/Expansion.lean
import GroupBetti.Statement.Hilbert

/-! # The expansion criterion and the two decay regimes -/
noncomputable section
namespace GroupBetti.MW
open scoped Classical

/-- Nonamenability in the finite-set Følner formulation. -/
def Nonamenable (G : Type*) [Group G] [DecidableEq G] : Prop :=
  ∃ S : Finset G, Burnside.Expands S

def theta (G : Type*) [Group G] [DecidableEq G] : ℝ :=
  if Nonamenable G then 1 else 1/3

end GroupBetti.MW
