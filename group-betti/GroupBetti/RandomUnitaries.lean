-- group-betti/GroupBetti/RandomUnitaries.lean
import GroupBetti.AlmostSure
import GroupBetti.RandomTrace
import GroupBetti.RDPolynomial

/-! # The joint statement on complex group algebras -/
noncomputable section
namespace GroupBetti.MW
open Filter MeasureTheory Overlap Mixed VN RD
open scoped ENNReal Classical Topology

variable {G Ω Λ : Type*} [Group G] [Fintype Ω] [MeasurableSpace Λ]
  {P : Measure Λ} {μ : Law Ω} {step : Ω → G}
  {D : FC.Q G → ℕ} {θ C s : ℝ} {k : ℕ} {Y : Λ → ℕ → Fin k → FC.Q G}

/-- A single event supports all group-algebra elements, with no restriction
on their coefficients. The norm is taken on the regular Hilbert space of
the corresponding group. The trace equality is eventual and exact. -/
def Joint (X : ℕ → Fin k → G) : Prop :=
  ∀ A : MonoidAlgebra ℂ (FP G (Fin k)),
    Tendsto (fun n => ‖regularOp (Mixed.push ℂ (X n) A)‖) atTop (𝓝 ‖regularOp A‖) ∧
    ∀ j : ℕ, ∀ᶠ n in atTop,
      vec (regularOp ((Mixed.push ℂ (X n) A)^j)) 1 = vec (regularOp (A^j)) 1

theorem Strong.joint {X : ℕ → Fin k → G} (h : Strong X) (ht : ExactTrace X) :
    Joint X := by
  intro A
  constructor
  · simp only [regularOp_push]
    exact h A.coeff.support A.coeff
  · intro j
    simp only [regularOp_trace]
    exact ht.2 A j

theorem LpConclusion.joint (h : LpConclusion μ step θ) (ht : 0 < θ)
    (hy : Coupled P μ (FC.proj G ∘ step) Y)
    (hD : Length D) (hRD : RapidDecay D C s) (hC : 0 < C) (hS : 0 ≤ s) :
    ∀ᵐ ω ∂P, Joint (Y ω) := by
  filter_upwards [h.strong ht hy hD hRD hC hS, h.exactTrace ht hy] with ω hs hω
  exact hs.joint hω

end GroupBetti.MW
