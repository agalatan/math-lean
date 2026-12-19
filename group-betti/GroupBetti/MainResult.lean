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
  by_contra h
  have hc := not_subsingleton_iff_nontrivial.mp h
  obtain ⟨_,_,hl,hq⟩ := above_one hp hc (law_range hp hc hn)
  obtain ⟨X,hX⟩ := ((hasLpClass_iff hl.le).mpr hq).lawless_global hl I w hw
  exact hX (hlaw X)

theorem burnside : BurnsideClaim p := by
  intro hp
  exact bounded_exponent_zero hp (by decide : 0 < 5) (FreeBurnside.pow_eq_one 2 5)

end GroupBetti
