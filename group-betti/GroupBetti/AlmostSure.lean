-- group-betti/GroupBetti/AlmostSure.lean
import GroupBetti.RandomMoments
import GroupBetti.RDStrong
import GroupBetti.RDMetrics
import GroupBetti.General

/-! # Strong convergence of randomly substituted finite sums
A single conull event works for all finite sums and all complex
coefficients. The time marginals need no independence across n.
-/
noncomputable section
namespace GroupBetti.MW
open Filter MeasureTheory Overlap Mixed
open scoped ENNReal Classical Topology

variable {G Ω Λ : Type*} [Group G] [Fintype Ω] [MeasurableSpace Λ]
  {P : Measure Λ} {μ : Law Ω} {step : Ω → G} {len L : G → ℕ}
  {θ C s : ℝ} {B k : ℕ} {X : Λ → ℕ → Fin k → G}

def Strong (Y : ℕ → Fin k → G) : Prop :=
  ∀ (T : Finset (FP G (Fin k))) (f : FP G (Fin k) → ℂ),
    Tendsto (fun n => ‖RD.eval (subst (Y n)) T f‖) atTop
      (𝓝 ‖RD.eval (MonoidHom.id _) T f‖)

theorem ae_strong (h : PolynomialRisk μ step len θ) (ht : 0 < θ)
    (hb : Balls len B) (hl : Length len)
    (hs : ∀ i, len (step i) ≤ 1) (hx : Coupled P μ step X)
    (hL : Length L) (hRD : RD.RapidDecay L C s) (hC : 0 < C) (hS : 0 ≤ s) :
    ∀ᵐ ω ∂P, Strong (X ω) := by
  obtain ⟨len',D,hl',hs',hD,hD'⟩ := RD.normalize hL hRD hC hS step
  let U := fun g => max (len g) (len' g)
  have he (g : G) : len g ≤ U g := le_max_left _ _
  have hu : Length U := hl.supLen hl'
  have hu' (i : Ω) : U (step i) ≤ 1 := max_le (hs i) (hs' i)
  have hr : RD.RapidDecay U D s :=
    fun r T f hf => hD' r T f (fun g hg => (le_max_right _ _).trans (hf g hg))
  obtain ⟨a,ha,hae⟩ := ae_balls (h.shrink he) ht (hb.positive hl) (hb.shrink he) hu hu' hx
  filter_upwards [hae] with ω hω
  have hh := rpow_growing hu ha (hω.mono fun _ hh => hh.2) (hω.mono fun _ hh => hh.1)
  exact RD.strong hr hD hS (by positivity : 0 < a/2) ht (freeLength _ hu) hh

section Quotient

variable {Y : Λ → ℕ → Fin k → FC.Q G} {D : FC.Q G → ℕ}

theorem LpConclusion.strong (h : LpConclusion μ step θ) (ht : 0 < θ)
    (hy : Coupled P μ (FC.proj G ∘ step) Y)
    (hD : Length D) (hRD : RD.RapidDecay D C s) (hC : 0 < C) (hS : 0 ≤ s) :
    ∀ᵐ ω ∂P, Strong (Y ω) := by
  obtain ⟨_,_,len,B,hl,hs,hb,hr⟩ := h
  exact ae_strong hr ht hb hl hs hy hD hRD hC hS

end Quotient
end GroupBetti.MW
