-- group-betti/GroupBetti/MainResult.lean
import GroupBetti.Statement
import GroupBetti.Applications
import GroupBetti.Endpoint
import GroupBetti.Inclusion
import GroupBetti.OrderEndpoints

/-! # The mixed-word bounds and the law obstruction -/
namespace GroupBetti
open MW Burnside
open scoped ENNReal
variable {G Ω : Type*} [Group G] [Fintype Ω] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The positive trace version of exponential avoidance. -/
theorem mixed_words [DecidableEq G] [Group.FG G] (μ : MW.Overlap.Law Ω) (step : Ω → G) :
    TraceClaim μ step := by
  intro hb hg hw
  have H := MW.exponential_of_trace hb hg hw
  exact ⟨H.1,H.2.1,H.all_times⟩

/-- Exponential avoidance throughout the range up to the Hilbert exponent. -/
theorem mixed_words_le_two [DecidableEq G] (μ : MW.Overlap.Law Ω) (step : Ω → G) :
    MixedWordsClaim μ step p := by
  intro hp h2 hc hn hg hw
  have H := MW.exponential_of_hilbert_class (MW.hilbert_of_le_two hp h2 hc hn) hg hw
  exact ⟨H.1,H.2.1,H.all_times⟩

theorem dictionary [DecidableEq G] (μ : MW.Overlap.Law Ω) (step : Ω → G) :
    DictionaryClaim μ step p := by
  intro hp hc hg hw hn
  exact (MW.quantitative hp hc hg hw hn).uniform (MW.theta_pos G).le

theorem vanishing_of_law {I : Type*} [Fintype I] (w : FreeGroup I) :
    LawClaim G p w := by
  rintro hp hn ⟨hw,hlaw⟩
  by_cases hc : ∀ K : Subgroup G, Group.FG K → Group.IsVirtuallyCyclic K
  · rcases hp.eq_or_lt with he | hp'
    · have hpt : p ≠ ⊤ := by rintro rfl; simp at he
      have h1 : p = 1 :=
        (ENNReal.toReal_eq_toReal_iff' hpt ENNReal.one_ne_top).mp (by simpa using he.symm)
      subst p
      exact locally_cyclic_zero hc (hn.resolve_left (by norm_num))
    exact reducedLp_vanishing_global hp' hw hlaw
  exact vanishing_of_law_local hp (.inr hc) hw hlaw

theorem burnside : BurnsideClaim p := by
  intro hp
  exact bounded_exponent_zero hp (by decide : 0 < 5) (FreeBurnside.pow_eq_one 2 5)

end GroupBetti
