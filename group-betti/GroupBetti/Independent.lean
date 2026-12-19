-- group-betti/GroupBetti/Independent.lean
import GroupBetti.VisibilityBounds
import Mathlib.Probability.Independence.Basic

/-! # Visibility against a random target independent of the trajectory

The walk and the target are measurable random variables on one ambient
probability space. The splitting identity below uses Mathlib's independence
of random variables and the finite trajectory law. Only finitely many
target coordinates enter the discrepancy event at any fixed trajectory.
-/
noncomputable section
namespace GroupBetti.MW
open Real Overlap FC Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

section
variable {Λ Ω T : Type*} [MeasurableSpace Λ] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype Ω] [MeasurableSpace T]
    {P : Measure Λ} {X : Λ → Ω} {U : Λ → T}

theorem independent_split (ν : Law Ω) (hx : Measurable X) (hu : Measurable U)
    (hi : IndepFun X U P) (hl : ∀ x, P (X ⁻¹' {x}) = ENNReal.ofReal (ν.w x))
    (D : Ω → Set T) (hd : ∀ x, MeasurableSet (D x)) :
    P {ω | U ω ∈ D (X ω)} =
      ∫⁻ ω, ENNReal.ofReal (ν.pr (fun x => U ω ∈ D x)) ∂P := by
  let A (x : Ω) := X ⁻¹' {x} ∩ U ⁻¹' D x
  have he : {ω | U ω ∈ D (X ω)} = ⋃ x, A x := by
    ext ω
    constructor
    · exact fun h => Set.mem_iUnion.mpr ⟨X ω,rfl,h⟩
    · intro h
      obtain ⟨x,hx',hu'⟩ := Set.mem_iUnion.mp h
      change X ω = x at hx'
      change U ω ∈ D (X ω)
      exact hx'.symm ▸ (show U ω ∈ D x from hu')
  have hp : Pairwise (Function.onFun Disjoint A) := by
    intro x y h
    exact Set.disjoint_left.mpr fun ω hx' hy' => h
      ((show X ω = x from hx'.1).symm.trans (show X ω = y from hy'.1))
  have hm (x) : MeasurableSet (A x) :=
    (hx (measurableSet_singleton x)).inter (hu (hd x))
  let V (x : Ω) := (U ⁻¹' D x).indicator (fun _ => ENNReal.ofReal (ν.w x))
  have hv (x) : Measurable (V x) := measurable_const.indicator (hu (hd x))
  have hs (ω) : ENNReal.ofReal (ν.pr (fun x => U ω ∈ D x)) = ∑ x, V x ω := by
    unfold Law.pr
    rw [ENNReal.ofReal_sum_of_nonneg (by intro x _; split; exact ν.pos x; exact le_rfl)]
    apply sum_congr rfl
    intro x _
    by_cases h : U ω ∈ D x <;> simp [V,h]
  rw [he,measure_iUnion hp hm,tsum_fintype]
  simp_rw [hs]
  rw [lintegral_finsetSum univ (fun x _ => hv x)]
  refine sum_congr rfl fun x _ => ?_
  unfold A V
  rw [hi.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton x) (hd x),hl,
    lintegral_indicator (hu (hd x)),setLIntegral_const]
end

namespace Visible
variable {G Ω : Type*} [Group G] [Fintype Ω] {μ : Overlap.Law Ω}
    {step : Ω → G} {B : G → G → ℝ} {θ : ℝ} {n : ℕ}

/-- The event in Proposition 6, for one trajectory and one target. -/
def targetEvent (step : Ω → G) (B : G → G → ℝ) (z : Option G) (y : G → G)
    (δ ρ : ℝ) (w : Fin n → Ω) : Set (G → ℝ) :=
  {u | (((Icc 1 (n/2)).filter (fun j =>
      δ < |channel z (B (walk step w n)) (walk step w j * y (walk step w j)) -
        u (walk step w j * y (walk step w j))|)).card : ℝ) < ρ * n}

omit [Fintype Ω] in
theorem targetEvent_measurable (z : Option G) (y : G → G)
    (δ ρ : ℝ) (w : Fin n → Ω) : MeasurableSet (targetEvent step B z y δ ρ w) := by
  let v (j) := walk step w j * y (walk step w j)
  let a (j) := channel z (B (walk step w n)) (v j)
  let p (j : ℕ) (u : G → ℝ) := δ < |a j - u (v j)|
  have hm (j) : MeasurableSet {u | p j u} := by
    simp only [p,← Real.norm_eq_abs]
    exact measurableSet_lt measurable_const (measurable_const.sub (measurable_pi_apply (v j))).norm
  change MeasurableSet {u | (((Icc 1 (n/2)).filter (fun j => p j u)).card : ℝ) < ρ * n}
  simp_rw [← Finset.sum_boole]
  exact measurableSet_lt (Finset.measurable_fun_sum _
    (f:=fun j u => if p j u then (1:ℝ) else 0)
    (fun j _ => Measurable.ite (hm j) measurable_const measurable_const)) measurable_const

/-- The same constants and sensors work both pointwise and for all joint
probability spaces with an independent, measurable target. -/
def JointTests [MeasurableSpace Ω] (μ : Overlap.Law Ω) (step : Ω → G) (B : G → G → ℝ)
    (θ : ℝ) : Prop :=
  ∃ (Y : Finset G) (y : Option G → G → G) (δ ρ c C : ℝ),
    (∀ z, z ≠ some 1 → ∀ g, y z g ∈ Y) ∧ (∀ g, y none g = y none 1) ∧
    0 < δ ∧ 0 < ρ ∧ 0 < c ∧ 0 < C ∧
    ∀ z, z ≠ some 1 → ∀ n : ℕ,
      (∀ u : G → ℝ, miss μ step B z (y z) δ ρ n u ≤ C * exp (-(c * (n:ℝ)^θ))) ∧
      ∀ {Λ : Type*} [MeasurableSpace Λ] (P : Measure Λ) [IsProbabilityMeasure P]
        (X : Λ → Fin n → Ω) (U : Λ → G → ℝ), Measurable X → Measurable U →
        IndepFun X U P → (∀ w, P (X ⁻¹' {w}) = ENNReal.ofReal ((μ.iid (Fin n)).w w)) →
        P {ω | U ω ∈ targetEvent step B z (y z) δ ρ (X ω)} ≤
          ENNReal.ofReal (C * exp (-(c * (n:ℝ)^θ)))

theorem UniformTests.joint [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (h : UniformTests μ step B θ) : JointTests μ step B θ := by
  obtain ⟨Y,y,δ,ρ,c,C,hy,hy',hδ,hρ,hc,hC,h⟩ := h
  refine ⟨Y,y,δ,ρ,c,C,hy,hy',hδ,hρ,hc,hC,fun z hz n => ⟨h z hz n,?_⟩⟩
  intro Λ _ P _ X U hx hu hi hl
  rw [independent_split (μ.iid (Fin n)) hx hu hi hl _
    (targetEvent_measurable z (y z) δ ρ)]
  refine (lintegral_mono (fun ω => ENNReal.ofReal_le_ofReal (h z hz n (U ω)))).trans ?_
  simp

end Visible

variable {G Ω : Type*} [Group G] [Fintype Ω] [DecidableEq G]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {μ : Overlap.Law Ω} {step : Ω → G} {p : ℝ≥0∞} [Fact (1 ≤ p)] {r : ℝ}

/-- Proposition 6 with the actual joint event and independent target. -/
theorem independent_target_visibility (hp : 1 ≤ p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hg : Generates μ step) (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G)
    (hr : p.toReal < r) :
    ∃ b : Q G → Q G → ℝ, HeatTransfer.RegularCocycle b ∧
      (∀ x, ∑ i, μ.w i * b (proj G (step i)) x = 0) ∧
      (∀ g, Memℓp (b g) (ENNReal.ofReal r)) ∧
      (∃ i x, 0 < μ.w i ∧ b (proj G (step i)) x ≠ 0) ∧
      Visible.JointTests μ (proj G ∘ step) b (theta G) := by
  obtain ⟨b,hb,hc,hm,hn',ht⟩ := fixed_target_visibility hp hne hg hn hr
  exact ⟨b,hb,hc,hm,hn',ht.joint⟩

end GroupBetti.MW
