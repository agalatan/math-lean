-- group-betti/GroupBetti/LpOrder.lean
import GroupBetti.OrderApplications
import GroupBetti.Volume
import GroupBetti.LpIncrease
import GroupBetti.LpConj

/-! # Conjugation gap and element orders for arbitrary finite real exponents

Only the positive support must generate. The original, possibly asymmetric
walk is used throughout. The auxiliary exponent increase is used for
the conjugation gap, while the rate uses the original exponent.
-/
noncomputable section
namespace GroupBetti.MW
open Finset FC Overlap Burnside Real
open scoped ENNReal Pointwise Classical

variable {G Ω : Type*} [Group G] [Fintype Ω] [DecidableEq G]
    {μ : Law Ω} {step : Ω → G} {p : ℝ≥0∞}

/-- For p = 1 the upward persistence theorem supplies an exponent above one. -/
theorem HasLpClass.conj_expands (h : HasLpClass G p) (hp : 1 ≤ p.toReal)
    {S : Finset G} (h1 : (1:G) ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (he : Expands S) :
    ConjExpands S (fun x => (orbit x).Infinite) := by
  let q := ENNReal.ofReal (p.toReal+1)
  have heq : q.toReal = p.toReal+1 := ENNReal.toReal_ofReal (by linarith)
  have hq : p.toReal < q.toReal := by linarith
  obtain ⟨b,hb,hm,hn⟩ := h.increase hp hq he
  exact HeatTransfer.lp_conj_expands_of_reduced h1 hsym hgen he
    (hp.trans_lt hq) hb hm hn

/-- Two exponential atom bounds on the quotient. -/
theorem disperses_of_gaps
    (he : Expands (HeatTransfer.symmetric (HeatTransfer.push μ step)))
    (hconj : ConjExpands (HeatTransfer.symmetric (HeatTransfer.push μ step))
      (fun x => (orbit x).Infinite))
    (hf : (centre G : Set G).Finite) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ Disperses μ (proj G ∘ step) K c 1 := by
  have inv (s x : G) (hx : (orbit x).Infinite) : (orbit (s*x*s⁻¹)).Infinite := by
    intro hy
    apply hx
    refine hy.subset ?_
    rintro _ ⟨t,rfl⟩
    exact ⟨t*s⁻¹, by group⟩
  obtain ⟨K,c,hK,hc',hdis⟩ :=
    HeatTransfer.weighted_decay_on μ step _ he hconj (fun s _ => inv s)
  have hk : 0 < hf.toFinset.card := by
    refine Finset.card_pos.mpr ⟨1,?_⟩
    rw [Set.Finite.mem_toFinset]
    exact (centre G).one_mem
  refine ⟨hf.toFinset.card*K,c,by positivity,hc',fun n => ?_⟩
  simp only [Real.rpow_one,mul_assoc (hf.toFinset.card:ℝ),Function.comp_def]
  constructor
  · intro z
    exact proj_atom hf _ (fun ω => walk step ω n) _ (fun ω => map_walk (proj G) _ ω n)
      _ (hdis n).1 z
  · intro x y hx
    obtain ⟨u,rfl⟩ := FC.onto x
    have hu : (orbit u).Infinite := fun h =>
      hx ((QuotientGroup.eq_one_iff _).mpr h)
    refine proj_atom hf _ (fun ω => walk step ω n * u * (walk step ω n)⁻¹)
        _ ?_ _ (fun w => (hdis n).2 u w hu) y
    intro ω
    rw [map_mul,map_mul,map_inv,map_walk]


namespace Order

/-- Lemma 15. The limsup of the largest conjugation atom on the FC
quotient lies strictly between zero and one. -/
theorem lp_kappa (h : HasLpClass G p) (hp : 1 ≤ p.toReal) (hg : Generates μ step)
    (he : Expands (HeatTransfer.symmetric (HeatTransfer.push μ step))) :
    0 < kappa μ (proj G ∘ step) ∧ kappa μ (proj G ∘ step) < 1 := by
  obtain ⟨h1,hs,hgen⟩ := hg.hull
  have hc := h.conj_expands hp h1 hs hgen he
  let q := ENNReal.ofReal (p.toReal+1)
  have heq : q.toReal = p.toReal+1 := ENNReal.toReal_ofReal (by linarith)
  have hq : p.toReal < q.toReal := by linarith
  have hvol := fast_of_symmetric _ (HeatTransfer.expGrowth_of_expands he).fast
  obtain ⟨b,hb,hm,hn⟩ := h
  obtain ⟨v,_,hb',hh,hm',hn'⟩ := HeatTransfer.harmonic_replacement_of_growth _
    (HeatTransfer.push_pos μ step) hvol hp hq hb hm hn
  obtain ⟨hf,_,hd,_,_,⟨g,x,hx⟩,_⟩ :=
    descent_of_generates (by linarith : 0 < q.toReal) hg.closure hb' hh hm' hn'
  have hg1 : g ≠ 1 := by
    intro he
    subst g
    exact hx (by simpa using hd 1 1 x)
  have : Nontrivial (Q G) := ⟨g,1,hg1⟩
  obtain ⟨K,c,hK,hc',hdis⟩ := disperses_of_gaps he hc hf
  have ha : ExpAtoms μ (proj G ∘ step) K c := by
    intro n
    simpa only [Real.rpow_one,Atoms,endpt] using (hdis n).2
  exact ⟨kappa_pos μ _, (kappa_le hK ha).trans_lt
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr hc'))⟩

/-- Lemma 15 and the first assertion of Theorem 16. The exact numerical
threshold uses p, even when p = 1. -/
theorem lp_order (h : HasLpClass G p) (hp : 1 ≤ p.toReal) (hg : Generates μ step)
    (he : Expands (HeatTransfer.symmetric (HeatTransfer.push μ step))) :
    let Y := proj G ∘ step
    0 < kappa μ Y ∧ kappa μ Y < 1 ∧ ∀ v : ℝ, 0 < v →
      2*(p.toReal-1)*v < log (1/kappa μ Y) → FastOrder μ Y v ∧ FastOrder μ step v := by
  obtain ⟨hpos,hlt⟩ := lp_kappa h hp hg he
  exact ⟨hpos,hlt,fun _ hv hgap => lp h hp hg
    (fast_of_symmetric _ (HeatTransfer.expGrowth_of_expands he).fast) hv hgap⟩

end Order
end GroupBetti.MW
