-- group-betti/GroupBetti/Statement/Decay.lean
import GroupBetti.Statement.VonNeumann

noncomputable section
namespace GroupBetti.MW.RD
open GroupBetti.MW.VN
open scoped Classical
variable {D G : Type*} [Group D] [Group G]

def eval (φ : D →* G) (T : Finset D) (f : D → ℂ) : Op G :=
  ∑ x ∈ T, f x • lhs (φ x)

def RapidDecay (len : G → ℕ) (C s : ℝ) : Prop :=
  ∀ (R : ℕ) (T : Finset G) (f : G → ℂ), (∀ x ∈ T, len x ≤ R) →
    ‖eval (MonoidHom.id G) T f‖ ≤ C * (1+(R:ℝ))^s * ‖vec (eval (MonoidHom.id G) T f)‖

end GroupBetti.MW.RD
