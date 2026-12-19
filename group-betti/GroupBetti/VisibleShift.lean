-- group-betti/GroupBetti/VisibleShift.lean
import GroupBetti.VisibleDetection
import GroupBetti.VisibleAdaptive

/-! # Visibility of translated differences
For a fixed shift z the block starting at group element g examines
h = g⁻¹zg. Its coordinate is g times the previously chosen sensor for h.
-/
namespace GroupBetti.MW.Visible
open Finset Real Overlap
open scoped ENNReal Classical
noncomputable section

variable {G Ω : Type*} [Group G] [Fintype Ω] {n : ℕ}

def shiftArg (z g : G) := g⁻¹*z*g

theorem shiftArg_ne {z : G} (hz : z ≠ 1) (g : G) : shiftArg z g ≠ 1 := by
  intro he
  apply hz
  calc z = g * shiftArg z g * g⁻¹ := by unfold shiftArg; group
       _ = 1 := by rw [he]; group

def sensor (y : G → G) (z g : G) := g * y (shiftArg z g)

def difference (z : G) (v : G → ℝ) (x : G) := v x - v (z⁻¹*x)

variable (μ : Overlap.Law Ω) (step : Ω → G)

/-- The sensor y and its finite range are common to all nontrivial shifts.
Only the prefix and shift choose which of these labels is used. -/
def Shifted (B : G → G → ℝ) (θ : ℝ) : Prop :=
  ∃ (Y : Finset G) (y : G → G) (δ ρ b K : ℝ),
    (∀ h, h ≠ 1 → y h ∈ Y) ∧ 0 < δ ∧ 0 < ρ ∧ 0 < b ∧ 0 < K ∧
    ∀ z : G, z ≠ 1 → ∀ (n : ℕ) (u : G → ℝ), (μ.iid (Fin n)).pr (fun ω =>
      (((Icc 1 (n/2)).filter (fun j =>
        δ < |difference z (B (walk step ω n)) (sensor y z (walk step ω j)) -
          u (sensor y z (walk step ω j))|)).card : ℝ) < ρ * n) ≤ K * exp (-(b * (n:ℝ)^θ))

end
end GroupBetti.MW.Visible
