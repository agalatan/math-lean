-- BurnsideCocycles/Base.lean
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace Burnside
open Filter
open scoped RealInnerProductSpace
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
abbrev Rep (G E : Type*) [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  G →* (E ≃ₗᵢ[ℝ] E)
def Cocycle (π : Rep G E) (b : G → E) : Prop :=
  ∀ g h : G, b (g * h) = b g + π g (b h)
def Mixing (π : Rep G E) : Prop :=
  ∀ v w : E, Tendsto (fun g : G => ⟪π g v, w⟫) cofinite (nhds 0)
def Proper (b : G → E) : Prop :=
  ∀ C : ℝ, {g : G | ‖b g‖ ≤ C}.Finite
def IsInner (π : Rep G E) (b : G → E) : Prop :=
  ∃ v : E, ∀ g : G, b g = v - π g v
end Burnside
