-- group-betti/GroupBetti/Applications.lean
import GroupBetti.BetaIff
import GroupBetti.WordAtomsBeta
import GroupBetti.AllTimesExponential

/-! # Vanishing of the harmonic trace at bounded exponent -/
noncomputable section
namespace GroupBetti.MW
open Hilbert
variable {G : Type*} [Group G]

/-- At the Hilbert exponent the vanishing theorem also kills the harmonic trace. -/
theorem chosenTrace_zero [Group.FG G] {m : ℕ} (hm : 0 < m)
    (hexp : ∀ g : G, g ^ m = 1) : chosenTrace G = 0 :=
  chosenTrace_eq_zero_iff.mpr (vanishing_of_exponent_gt_one (p := 2) (by norm_num) hm hexp)

end GroupBetti.MW
