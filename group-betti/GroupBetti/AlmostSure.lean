-- group-betti/GroupBetti/AlmostSure.lean
import GroupBetti.RandomMoments
import GroupBetti.RDStrong
import GroupBetti.RDMetrics
import GroupBetti.Volume
import GroupBetti.ReducedLp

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

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Y : Λ → ℕ → Fin k → FC.Q G} {D : FC.Q G → ℕ}

theorem LpConclusion.strong (h : LpConclusion μ step θ) (ht : 0 < θ)
    (hy : Coupled P μ (FC.proj G ∘ step) Y)
    (hD : Length D) (hRD : RD.RapidDecay D C s) (hC : 0 < C) (hS : 0 ≤ s) :
    ∀ᵐ ω ∂P, Strong (Y ω) := by
  obtain ⟨_,_,len,B,hl,hs,hb,hr⟩ := h
  exact ae_strong hr ht hb hl hs hy hD hRD hC hS

variable [DecidableEq G]

/-- Every nonzero reduced regular class at a finite real p > 1 suffices.
Rapid decay is required only on the FC quotient and may be given
relative to an arbitrary length, independent of the generating law. -/
theorem reduced_strong (hp : 1 < p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hg : Generates μ step) (hw : ∀ i, 0 < μ.w i)
    (hy : Coupled P μ (FC.proj G ∘ step) Y)
    (hD : Length D) (hRD : RD.RapidDecay D C s) (hC : 0 < C) (hS : 0 ≤ s) :
    ∀ᵐ ω ∂P, Strong (Y ω) :=
  (risk_of_lp_class ((hasLpClass_iff hp.le).mpr hne) hp hg hw).strong
    (by norm_num) hy hD hRD hC hS

/-- The version including p = 1 assumes the superpolynomial growth hypothesis. -/
theorem growth_strong (hp : 1 ≤ p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hg : Generates μ step) (hw : ∀ i, 0 < μ.w i)
    (hv : HeatTransfer.FastGrowth (HeatTransfer.push μ step).S)
    (hy : Coupled P μ (FC.proj G ∘ step) Y)
    (hD : Length D) (hRD : RD.RapidDecay D C s) (hC : 0 < C) (hS : 0 ≤ s) :
    ∀ᵐ ω ∂P, Strong (Y ω) :=
  (risk_of_growth ((hasLpClass_iff hp).mpr hne) hp hg hw hv).strong
    (by norm_num) hy hD hRD hC hS

theorem beta_strong [Group.FG G] (h : 0 < Burnside.betaOne G)
    (hg : Generates μ step) (hw : ∀ i, 0 < μ.w i)
    (hy : Coupled P μ (FC.proj G ∘ step) Y)
    (hD : Length D) (hRD : RD.RapidDecay D C s) (hC : 0 < C) (hS : 0 ≤ s) :
    ∀ᵐ ω ∂P, Strong (Y ω) := by
  obtain ⟨_,_,len,B,hl,hs,hb,hr,_⟩ := exponential_of_trace h hg hw
  exact ae_strong hr zero_lt_one hb hl hs hy hD hRD hC hS

end Quotient
end GroupBetti.MW
