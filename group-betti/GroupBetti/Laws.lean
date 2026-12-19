-- group-betti/GroupBetti/Laws.lean
import GroupBetti.Volume
import GroupBetti.ReducedLp

/-! # Probabilistic identities for the actual group, before FC descent -/
noncomputable section
namespace GroupBetti.MW
open Finset Filter Real Overlap
open scoped ENNReal Pointwise Classical Topology
variable {G Ω : Type*} [Group G] [Fintype Ω] {μ : Law Ω} {step : Ω → G}
    {p : ℝ≥0∞} {k : ℕ} {θ : ℝ}

/-- The probability of an ordinary relation in k independent endpoints. -/
def lawProbability (μ : Law Ω) (step : Ω → G) (w : FreeGroup (Fin k)) (n : ℕ) :=
  ((μ.iid (Fin n)).iid (Fin k)).pr (fun ω =>
    FreeGroup.lift (fun i => walk step (ω i) n) w = 1)

theorem LpConclusion.ordinary (h : LpConclusion μ step θ) (hθ : 0 < θ)
    {w : FreeGroup (Fin k)} (hw : w ≠ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      lawProbability μ step w n ≤ exp (-(c*(n:ℝ)^θ)) := by
  obtain ⟨_,_,len,_,_,_,_,hr⟩ := h
  obtain ⟨α,hα,c,hc,h⟩ := Marking.supply_of_polynomial hr hθ {1}
  let M := w.toWord.length
  have t : Tendsto (fun n : ℕ => (n:ℝ)^θ) atTop atTop :=
    (tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop
  refine ⟨c,hc,?_⟩
  filter_upwards [h,t.eventually (eventually_ge_atTop (((k:ℝ)+M)/α))] with n hn hs
  have hh : (k:ℝ)+M ≤ α*(n:ℝ)^θ := by
    rw [mul_comm]; exact (div_le_iff₀ hα).mp hs
  refine le_trans ?_ (hn k M (by linarith [add_one_le_exp (α*(n:ℝ)^θ)])
    (by linarith [add_one_le_exp (α*(n:ℝ)^θ)]))
  apply Law.mono
  intro ω hω hgood
  let X := fun i => walk step (ω i) n
  have hproj : Avoid (FC.proj G ∘ X) {1} M := by
    have e : FC.proj G ∘ X = fun i => walk (FC.proj G ∘ step) (ω i) n :=
      funext fun _ => map_walk _ _ _ _
    rw [e]
    simpa using hgood
  exact (hproj.upstairs (by simp)).free hw le_rfl hω


theorem LpConclusion.limit (h : LpConclusion μ step θ) (hθ : 0 < θ)
    {w : FreeGroup (Fin k)} (hw : w ≠ 1) :
    Tendsto (lawProbability μ step w) atTop (𝓝 0) := by
  obtain ⟨c,hc,he⟩ := h.ordinary hθ hw
  have t : Tendsto (fun n : ℕ => (n:ℝ)^θ) atTop atTop :=
    (tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => exp (-(c*(n:ℝ)^θ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (t.const_mul_atTop hc))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ he
  exact Eventually.of_forall fun _ => Law.nonneg _ _

variable [DecidableEq G] [Fact (1 ≤ p)]

theorem positive_limsup_fast (hg : Generates μ step) (hw : ∀ a, 0 < μ.w a)
    (hv : HeatTransfer.FastGrowth (HeatTransfer.push μ step).S) (hp : 1 ≤ p.toReal)
    {w : FreeGroup (Fin k)} (hne : w ≠ 1)
    (hl : 0 < limsup (lawProbability μ step w) atTop) :
    Subsingleton (ReducedLp G p) := by
  refine (reducedLp_subsingleton_iff hp).mpr fun h => ?_
  have hlim := (risk_of_growth h hp hg hw hv).limit (by norm_num) hne
  exact hl.ne (hlim.limsup_eq.symm)

theorem positive_limsup (hg : Generates μ step) (hw : ∀ a, 0 < μ.w a)
    (hp : 1 < p.toReal) {w : FreeGroup (Fin k)} (hne : w ≠ 1)
    (hl : 0 < limsup (lawProbability μ step w) atTop) :
    Subsingleton (ReducedLp G p) := by
  refine (reducedLp_subsingleton_iff hp.le).mpr fun h => ?_
  have hlim := (risk_of_lp_class h hp hg hw).limit (by norm_num) hne
  exact hl.ne (hlim.limsup_eq.symm)

end GroupBetti.MW
