-- group-betti/GroupBetti/OrderEndpoints.lean
import GroupBetti.OrderAlmostSure
import GroupBetti.DictionaryEstimates

/-! # Closed order bounds on the group and its quotient, including p = 1 -/
namespace GroupBetti.MW.Order
open Real Overlap Filter MeasureTheory
open scoped ENNReal Classical
noncomputable section

variable {G Ω T : Type*} [Group G] [Fintype Ω] {μ : Law Ω}
    {X : Ω → G} {P : OuterMeasure T} {W : ℕ → T → G}

theorem ae_diverges (h : ∀ v : ℝ, 0 < v → FastOrder μ X v) (hw : Marginals μ X P W) :
    ∀ᵐ x ∂P, liminf (fun n => orderExponent n (W n x)) atTop = ⊤ := by
  let L := fun x => liminf (fun n => orderExponent n (W n x)) atTop
  have ha : ∀ᵐ x ∂P, ∀ j : ℕ, ENNReal.ofReal ((j : ℝ) + 1) ≤ L x := by
    apply ae_all_iff.mpr
    intro j
    exact (h _ (by positivity)).ae_liminf hw
  filter_upwards [ha] with x hx
  change L x = ⊤
  by_contra hn
  obtain ⟨j,hj⟩ := exists_nat_gt (L x).toReal
  have hj' := ENNReal.toReal_mono hn (hx j)
  rw [ENNReal.toReal_ofReal (by positivity)] at hj'
  linarith

variable [DecidableEq G] {Z : ℕ → T → FC.Q G}

/-- A single countable intersection handles all finite rates on both groups.
There is no independence hypothesis on the family indexed by time. -/
theorem one_ae (hc : Nontrivial (ReducedLp G 1)) (hg : Generates μ X)
    (he : Nonamenable G) (hw : Marginals μ X P W) (hz : Marginals μ (FC.proj G ∘ X) P Z) :
    ∀ᵐ x ∂P, liminf (fun n => orderExponent n (W n x)) atTop = ⊤ ∧
      liminf (fun n => orderExponent n (Z n x)) atTop = ⊤ := by
  obtain ⟨hl,hu,hr,_⟩ := order_rates (by norm_num) hc hg he
  have ht : 0 < log (1/kappa μ (FC.proj G ∘ X)) := by
    rw [one_div,log_inv]
    exact neg_pos.mpr (log_neg hl hu)
  have both (v : ℝ) (hv : 0 < v) := hr v hv (by simpa using ht)
  exact (ae_diverges (fun v hv => (both v hv).2) hw).and
    (ae_diverges (fun v hv => (both v hv).1) hz)

/-- Original walk, using the strict gain whenever a return block is chosen.
The formulation at a common marginal law requires no independence assumptions
on the realizations of the endpoints. -/
theorem period_ae {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (h : Nontrivial (ReducedLp G p)) (hp : 1 < p.toReal) (hg : Generates μ X)
    (he : Nonamenable G)
    (hw : Marginals μ X P W) :
    let Y := FC.proj G ∘ X
    let L := fun x => liminf (fun n => orderExponent n (W n x)) atTop
    (∀ᵐ x ∂P, ENNReal.ofReal (log (1/kappa μ Y) / (2*(p.toReal-1))) ≤ L x) ∧
    ∀ d : ℕ, 0 < d → 0 < returnMass μ Y d →
      ∃ hm : returnMass μ Y d < 1,
        let a := returnMass μ Y d
        let ρ := retained μ Y d hm
        ∀ᵐ x ∂P, ENNReal.ofReal (((1-a)/d * log (1/kappa ρ (endpt Y d))) /
          (2*(p.toReal-1))) ≤ L x := by
  obtain ⟨hl,hu,hr,hd,_⟩ := order_rates hp.le h hg he
  have ht : 0 < log (1/kappa μ (FC.proj G ∘ X)) := by
    rw [one_div,log_inv]
    exact neg_pos.mpr (log_neg hl hu)
  have hc : 0 < 2*(p.toReal-1) := by positivity
  constructor
  · exact ae_threshold (div_pos ht hc)
      (fun v hv hs => (hr v hv ((lt_div_iff₀' hc).mp hs)).2) hw
  · intro d hd' ha
    obtain ⟨hm,_,_,_,_,_,hs,hr'⟩ := hd d hd' ha
    exact ⟨hm,ae_threshold (div_pos (ht.trans hs) hc)
      (fun v hv hb => (hr' v hv ((lt_div_iff₀' hc).mp hb)).2) hw⟩

/-- The projected walk has the same two lower bounds as the original walk. -/
theorem period_ae_projected {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (h : Nontrivial (ReducedLp G p)) (hp : 1 < p.toReal) (hg : Generates μ X)
    (he : Nonamenable G)
    (hw : Marginals μ (FC.proj G ∘ X) P Z) :
    let Y := FC.proj G ∘ X
    let L := fun x => liminf (fun n => orderExponent n (Z n x)) atTop
    (∀ᵐ x ∂P, ENNReal.ofReal (log (1/kappa μ Y) / (2*(p.toReal-1))) ≤ L x) ∧
    ∀ d : ℕ, 0 < d → 0 < returnMass μ Y d →
      ∃ hm : returnMass μ Y d < 1,
        let a := returnMass μ Y d
        let ρ := retained μ Y d hm
        ∀ᵐ x ∂P, ENNReal.ofReal (((1-a)/d * log (1/kappa ρ (endpt Y d))) /
          (2*(p.toReal-1))) ≤ L x := by
  obtain ⟨hl,hu,hr,hd,_⟩ := order_rates hp.le h hg he
  have ht : 0 < log (1/kappa μ (FC.proj G ∘ X)) := by
    rw [one_div,log_inv]
    exact neg_pos.mpr (log_neg hl hu)
  have hc : 0 < 2*(p.toReal-1) := by positivity
  constructor
  · exact ae_threshold (div_pos ht hc)
      (fun v hv hs => (hr v hv ((lt_div_iff₀' hc).mp hs)).1) hw
  · intro d hd' ha
    obtain ⟨hm,_,_,_,_,_,hs,hr'⟩ := hd d hd' ha
    exact ⟨hm,ae_threshold (div_pos (ht.trans hs) hc)
      (fun v hv hb => (hr' v hv ((lt_div_iff₀' hc).mp hb)).1) hw⟩

end
end GroupBetti.MW.Order
