-- BurnsideCocycles/Orbit.lean
import BurnsideCocycles.Heat

noncomputable section
namespace Burnside
open Finset
variable {G : Type*} [Group G] [DecidableEq G] {S : Finset G}

def conjWalk (S : Finset G) (f : G → ℝ) (y : G) : ℝ :=
  (∑ s ∈ S, f (s⁻¹*y*s))/S.card

def deltaAt (h y : G) : ℝ := if y = h then 1 else 0

def conjSet (S A : Finset G) : Finset G :=
  S.biUnion fun s => A.image fun g => s*g*s⁻¹

def ConjExpands (S : Finset G) (P : G → Prop) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ A : Finset G, (∀ a ∈ A, P a) →
    (1+ε) * (A.card : ℝ) ≤ ((conjSet S A).card : ℝ)

end Burnside
