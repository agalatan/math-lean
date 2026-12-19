-- group-betti/GroupBetti/Statement.lean
import GroupBetti.ChainWord
import GroupBetti.OverlapIID
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.FreeGroup.Basic

/-! # Mixed equations and ordinary laws

The group in the two probability bounds is the group in which the
equations are evaluated. The main results take it to be the FC quotient.
A letter in MW.Avoid has a coefficient, a variable index and a sign.
The last coefficient is separate. The forbidden event is a union over all
nonempty reduced variable spellings, before taking its probability.
-/

noncomputable section
namespace GroupBetti
open MW MW.Overlap Real
open scoped Classical
variable {G Ω : Type*} [Group G] [Fintype Ω]

/-- Words of radius at most T in the step alphabet and its inverses. -/
def ball (step : Ω → G) (T : ℕ) : Set G :=
  {u | ∃ l : List G, l.prod = u ∧ l.length ≤ T ∧
    ∀ x ∈ l, ∃ i : Ω, x = step i ∨ x = (step i)⁻¹}

def failure (μ : Law Ω) (step : Ω → G) (n k D : ℕ) (A : Set G) : ℝ :=
  ((μ.iid (Fin n)).iid (Fin k)).pr
    (fun ω => ¬Avoid (fun i => walk step (ω i) n) A D)

/-- The coefficient radius applies separately at each occurrence. -/
def ExponentialAvoidance (μ : Law Ω) (step : Ω → G) : Prop :=
  ∃ α c C : ℝ, 0 < α ∧ 0 < c ∧ 0 < C ∧ ∀ n k : ℕ, (k:ℝ) ≤ exp (α*n) →
    GroupBetti.failure μ step n k ⌊exp (α*n)⌋₊ (GroupBetti.ball step ⌊α*n⌋₊) ≤ C*exp (-(c*n))

def DictionaryEstimate (μ : Law Ω) (step : Ω → G) (θ : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (n k D T : ℕ) (A : Finset G),
    (A : Set G) ⊆ GroupBetti.ball step T →
    GroupBetti.failure μ step n k D A ≤
      C * ((2+n+k+D+A.card+T : ℕ) : ℝ)^C * exp (-(c*(n:ℝ)^θ))

def OrdinaryLaw (G : Type*) [Group G] {I : Type*} (w : FreeGroup I) : Prop :=
  w ≠ 1 ∧ ∀ X : I → G, FreeGroup.lift X w = 1

end GroupBetti
