-- group-betti/GroupBetti/OrderTheorem.lean
import GroupBetti.LpOrder
import GroupBetti.OrderRefinedLp
import GroupBetti.OrderRetained
import GroupBetti.OrderPositive

/-! # The complete quantitative order statement, with the strict gain
The largest atom is a supremum over all conjugation inputs other than one
and all outputs. The retained probability law is constructed on d-step paths.
Every probability bound holds for every length n. -/
namespace GroupBetti.MW.Order
open Finset Real Overlap FC
open scoped Classical ENNReal
noncomputable section

variable {G Ω : Type*} [Group G] [Fintype Ω] {μ : Law Ω}
    {X : Ω → G} {p : ℝ≥0∞}

/-- Every nonempty positive word has infinite order in the absence of returns. -/
def NoPositiveTorsion (μ : Law Ω) (X : Ω → G) : Prop :=
  ∀ l : List Ω, l ≠ [] → (∀ i ∈ l, 0 < μ.w i) → ¬ IsOfFinOrder (l.map X).prod

/-- Lemma 15 and both alternatives of Theorem 16. -/
theorem order_rates_of_expansion [DecidableEq G] (h : HasLpClass G p) (hp : 1 ≤ p.toReal)
    (hg : Generates μ X)
    (he : Burnside.Expands (HeatTransfer.symmetric (HeatTransfer.push μ X))) :
    let Y := proj G ∘ X
    0 < kappa μ Y ∧ kappa μ Y < 1 ∧
    (∀ v : ℝ, 0 < v → 2*(p.toReal-1)*v < log (1/kappa μ Y) →
      FastOrder μ Y v ∧ FastOrder μ X v) ∧
    (∀ d : ℕ, 0 < d → 0 < returnMass μ Y d →
      ∃ hm : returnMass μ Y d < 1,
        let a := returnMass μ Y d
        let ρ := retained μ Y d hm
        let Z := endpt Y d
        ρ.pr (fun ω => Z ω = 1) = 0 ∧ Deleted μ Y ρ Z d a ∧
        0 < kappa ρ Z ∧ kappa ρ Z < 1 ∧ kappa μ Y ^ d = a + (1-a)*kappa ρ Z ∧
        log (1/kappa μ Y) < (1-a)/d * log (1/kappa ρ Z) ∧
        ∀ v : ℝ, 0 < v → 2*(p.toReal-1)*v < (1-a)/d * log (1/kappa ρ Z) →
          FastOrder μ Y v ∧ FastOrder μ X v) ∧
    ((¬∃ d : ℕ, 0 < d ∧ 0 < returnMass μ Y d) → NoPositiveTorsion μ Y) := by
  let Y := proj G ∘ X
  obtain ⟨hl,hu,hr⟩ := lp_order h hp hg he
  have hk : 0 < log (1/kappa μ Y) := by
    rw [one_div,log_inv]
    exact neg_pos.mpr (log_neg hl hu)
  have : Nontrivial (Q G) := nontrivial_of_gap hk
  refine ⟨hl,hu,hr,?_,?_⟩
  · intro d hd ha
    have hm := return_lt (μ:=μ) (X:=Y) hd hu
    have hh := retained_law μ Y d hm
    have hs := hh.strict hd ha hm hu
    exact ⟨hm,retained_no_returns μ Y d hm,hh,kappa_pos _ _,hs.1,
      hh.identity hd ha.le hm,hs.2,fun _ hv hv' =>
        refined_period h hp hg he hh hd ha.le hm hv hv'⟩
  · intro hn
    have hh (d : ℕ) (hd : 0 < d) : returnMass μ Y d = 0 :=
      le_antisymm (le_of_not_gt (fun e => hn ⟨d,hd,e⟩)) ((μ.iid _).nonneg _)
    exact positive_infinite hh

end
end GroupBetti.MW.Order
