-- group-betti/GroupBetti/Statement/Walk.lean
import GroupBetti.Statement.Walk.Probability
import GroupBetti.Statement.Walk.Words
import Mathlib.Algebra.Group.Subgroup.Lattice

/-! # Generating step laws and mixed words -/
noncomputable section
namespace GroupBetti.MW
open Overlap
variable {G Ω : Type*} [Group G] [Fintype Ω] [DecidableEq G]

/-- The positive support generates the group, with inverses allowed. -/
def Generates (μ : Law Ω) (step : Ω → G) :=
  Subgroup.closure ((HeatTransfer.active μ).image step : Set G) = ⊤

end GroupBetti.MW
