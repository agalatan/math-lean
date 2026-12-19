-- group-betti/GroupBetti/Statement/Walk/Probability.lean
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi

/-! # Finite laws and right random walks -/
noncomputable section
namespace GroupBetti.MW
namespace Overlap
open Finset
open scoped Classical
variable {G Ω : Type*} [Group G] [Fintype Ω]

/-- A probability distribution on a finite alphabet. Real weights let us take
finite sums and compare real error bounds without converting PMF values from ℝ≥0∞. -/
structure Law (Ω : Type*) [Fintype Ω] where
  w : Ω → ℝ
  pos : ∀ ω, 0 ≤ w ω
  total : ∑ ω, w ω = 1

def Law.pr (μ : Law Ω) (A : Ω → Prop) : ℝ := ∑ ω, if A ω then μ.w ω else 0

/-- The product distribution of independent samples indexed by `ι`. -/
def Law.iid (μ : Law Ω) (ι : Type*) [Fintype ι] [DecidableEq ι] : Law (ι → Ω) where
  w ω := ∏ i, μ.w (ω i)
  pos ω := prod_nonneg fun i _ => μ.pos _
  total := by
    rw [← Fintype.prod_sum (κ := fun _ : ι => Ω) (fun _ x => μ.w x)]
    simp [μ.total]

variable {n : ℕ}

/-- Multiply the first `j` steps on the right, stopping after the `n` available steps. -/
def walk (step : Ω → G) (ω : Fin n → Ω) : ℕ → G
  | 0 => 1
  | j+1 => walk step ω j * (if h : j < n then step (ω ⟨j,h⟩) else 1)

end Overlap

namespace HeatTransfer
open Finset
variable {Ω : Type*} [Fintype Ω] (μ : Overlap.Law Ω)

/-- Letters with strictly positive mass. -/
def active : Finset Ω := univ.filter (fun a => 0 < μ.w a)

end HeatTransfer
end GroupBetti.MW
