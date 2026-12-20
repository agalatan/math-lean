-- BurnsideCocycles/Moment.lean
import BurnsideCocycles.Base

namespace Burnside
open scoped RealInnerProductSpace
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A test coefficient may have its own exponent of summability. -/
def FiniteMoment (π : Rep G E) (ξ : E) : Prop :=
  ∃ q : ℕ, Summable (fun g : G => |⟪π g ξ, ξ⟫| ^ (q + 1))

end Burnside
