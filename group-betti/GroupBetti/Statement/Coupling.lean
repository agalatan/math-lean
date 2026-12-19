-- group-betti/GroupBetti/Statement/Coupling.lean
import GroupBetti.Statement.Walk
import Mathlib.MeasureTheory.Measure.Basic

/-! # Joint endpoint laws with arbitrary dependence between times -/
noncomputable section
namespace GroupBetti.MW
open MeasureTheory Overlap
open scoped ENNReal Classical
variable {G Ω Λ : Type*} [Group G] [Fintype Ω] [MeasurableSpace Λ] {k : ℕ}

/-- At each time the k endpoints have the joint independent walk law. -/
def Coupled (P : Measure Λ) (μ : Law Ω) (step : Ω → G)
    (X : Λ → ℕ → Fin k → G) : Prop :=
  ∀ (n : ℕ) (D : (Fin k → G) → Prop),
    P {x | D (X x n)} =
      ENNReal.ofReal (((μ.iid (Fin n)).iid (Fin k)).pr
        (fun ω => D (fun i => walk step (ω i) n)))

end GroupBetti.MW
