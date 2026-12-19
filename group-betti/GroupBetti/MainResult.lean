-- group-betti/GroupBetti/MainResult.lean
import GroupBetti.Statement
import GroupBetti.Applications

/-! # The mixed-word bounds and the law obstruction -/
namespace GroupBetti
open MW Burnside
open scoped ENNReal
variable {G Ω : Type*} [Group G] [Fintype Ω] {μ : MW.Overlap.Law Ω}
    {step : Ω → G} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Theorem 1 for independent, possibly nonsymmetric walks. -/
theorem mixed_words [DecidableEq G] [Group.FG G] (hb : 0 < betaOne G)
    (hg : MW.Generates μ step) (hw : ∀ i, 0 < μ.w i) :
    (FC.centre G : Set G).Finite ∧ (∀ x : FC.Q G, x ≠ 1 → (FC.orbit x).Infinite) ∧
    ExponentialAvoidance μ (FC.proj G ∘ step) :=
  MW.main hb hg hw

/-- Theorem 2 with the virtually cyclic exception only at the endpoint. -/
theorem dictionary [DecidableEq G] (hp : 1 ≤ p.toReal) (hc : Nontrivial (ReducedLp G p))
    (hg : MW.Generates μ step) (hw : ∀ i, 0 < μ.w i)
    (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G) :
    (FC.centre G : Set G).Finite ∧ (∀ x : FC.Q G, x ≠ 1 → (FC.orbit x).Infinite) ∧
    DictionaryEstimate μ (FC.proj G ∘ step) (MW.theta G) :=
  MW.theorem2_strong hp hc hg hw hn

theorem vanishing_of_law (hp : 1 ≤ p.toReal)
    (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G)
    {I : Type*} [Fintype I] {w : FreeGroup I} (hw : OrdinaryLaw G w) :
    Subsingleton (ReducedLp G p) :=
  MW.corollary9_global hp hn hw.1 hw.2

theorem burnside (hp : 1 ≤ p.toReal) :
    Subsingleton (ReducedLp (FreeBurnside 2 5) p) :=
  MW.reduced_B25_all hp

end GroupBetti
