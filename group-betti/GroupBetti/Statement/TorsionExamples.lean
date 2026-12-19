-- group-betti/GroupBetti/Statement/TorsionExamples.lean
import GroupBetti.Statement.Cohomology
import GroupBetti.Statement.Girth
import GroupBetti.Statement.Hilbert
import GroupBetti.Statement.Walk
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.ResiduallyFinite

/-! # Generating triples and cohomology in torsion groups -/
noncomputable section
namespace GroupBetti
open MW MW.Overlap Real
open scoped ENNReal Classical

/-- The group and generating pair are fixed before the choice of walk.
Generation holds for every endpoint, and the girth estimate holds at every time. -/
def FiveGirthClaim.{u} : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Group.FG G),
    Group.ResiduallyFinite G ∧ IsPGroup 5 G ∧
    ∃ a b : G, Subgroup.closure ({a,b} : Set G) = ⊤ ∧
      (∀ y : G, Subgroup.closure (Set.range (Girth.triple a b y)) = ⊤) ∧
      ∀ (Ω : Type u) [Fintype Ω] (μ : Law Ω) (step : Ω → G),
        Generates μ step → (∀ i, 0 < μ.w i) →
        ∃ α c C : ℝ, 0 < α ∧ 0 < c ∧ 0 < C ∧ ∀ n : ℕ,
          (μ.iid (Fin n)).pr (fun ω =>
            ∃ w : List (Option (Fin 2) × Bool), w ≠ [] ∧ w.IsChain Girth.Adj ∧
              (w.length : ℝ) < exp (α*n) ∧
              Girth.eval (Girth.triple a b (walk step ω n)) w = 1) ≤ C * exp (-(c*n))

/-- The same two-generator group has unbounded exponent, vanishing at
one and nonvanishing at every finite regular exponent at least two. -/
def TorsionProfileClaim (l : ℕ) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Group.FG G),
    Group.ResiduallyFinite G ∧ IsPGroup l G ∧
    (∀ m : ℕ, 0 < m → ∃ g : G, g ^ m ≠ 1) ∧
    Subsingleton (ReducedLp G 1) ∧
    (∀ (q : ℝ≥0∞) [Fact (1 ≤ q)], 2 ≤ q.toReal → Nontrivial (ReducedLp G q)) ∧
    ∃ a b : G, Subgroup.closure ({a,b} : Set G) = ⊤

end GroupBetti
