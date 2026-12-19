-- group-betti/GroupBetti/HarmonicReplacement.lean
import GroupBetti.DictionaryEstimates

/-! # Heat decay and harmonic descent for every finite target exponent

Both estimates use the original directed step weights. Zero weights are
permitted because generation is a property of the positive support.
-/
namespace GroupBetti.MW
open HeatTransfer
open scoped ENNReal Classical

variable {G Ω : Type*} [Group G] [DecidableEq G] [Fintype Ω]
    {μ : Overlap.Law Ω} {step : Ω → G} {p r : ℝ≥0∞}

theorem theta_le_one (G : Type*) [Group G] [DecidableEq G] : theta G ≤ 1 := by
  unfold theta
  split <;> norm_num

/-- Lemma 4. In addition to the walk bound the conclusion gives harmonic
cocycles simultaneously for every finite r above p. -/
theorem regular_harmonic_replacement [Fact (1 ≤ p)] (hp : 1 ≤ p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hg : Generates μ step) (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G) :
    OrdinaryDecay μ step (theta G) ∧
    ∀ r : ℝ≥0∞, p.toReal < r.toReal →
      ∃ b : G → G → ℝ, RegularCocycle b ∧ (∀ x, ∑ i, μ.w i * b (step i) x = 0) ∧
        (∀ g, Memℓp (b g) r) ∧ ∃ g x, b g x ≠ 0 := by
  have hc := (hasLpClass_iff hp).mpr hne
  have vol : FastGrowth (push μ step).S := by
    rcases hn with hp' | hn
    · exact hc.fast hp' hg
    have : Group.FG G := Group.fg_iff'.mpr ⟨_,(push μ step).S,rfl,hg⟩
    exact hc.fast_all hp hg hn
  constructor
  · unfold theta
    split
    · next ha => exact OrdinaryDecay.of_expansion (ha.expansion hg)
    exact OrdinaryDecay.of_growth (hc.exponential hp hg vol)
  intro r hr
  obtain ⟨b,hb,hm,hn⟩ := hc
  obtain ⟨v,_,hb',hh,hm',hn'⟩ := harmonic_replacement_of_growth _
    (push_pos μ step) vol hp hr hb hm hn
  exact ⟨center b v,hb',(push_harmonic μ step _).mp hh,hm',hn'⟩

/-- Lemma 5. Every nonzero harmonic regular cocycle descends with its
individual Fourier coordinates preserved. -/
theorem finite_fc_descent (hg : Generates μ step) (hr : 0 < r.toReal)
    {b : G → G → ℝ} (hb : RegularCocycle b) (hh : ∀ x, ∑ i, μ.w i * b (step i) x = 0)
    (hm : ∀ g, Memℓp (b g) r) (hne : ∃ g x, b g x ≠ 0) :
    (FC.centre G : Set G).Finite ∧ (∀ x : FC.Q G, x ≠ 1 → (FC.orbit x).Infinite) ∧
    (∀ g ∈ FC.centre G, ∀ x, b g x = 0) ∧
    RegularCocycle (FC.down b) ∧ (∀ x, ∑ i, μ.w i * FC.down b (FC.proj G (step i)) x = 0) ∧
    (∀ g, Memℓp (FC.down b g) r) ∧ (∃ i x, 0 < μ.w i ∧ FC.down b (FC.proj G (step i)) x ≠ 0) ∧
    (∀ g x, FC.down b (FC.proj G g) (FC.proj G x) = b g x) := by
  have hh' := (push_harmonic μ step _).mpr hh
  obtain ⟨hf,hi,hb',_,hm',_,hd⟩ := FC.descent_of_generates hr hg.closure hb hh' hm hne
  refine ⟨hf,hi,FC.zero_on_centre_of_generates hr hg.closure hb hh' hm,
    hb',?_,hm',?_,hd⟩
  · intro x
    obtain ⟨x,rfl⟩ := FC.onto x
    simp only [hd]
    exact hh x
  · obtain ⟨i,x,hi,hx⟩ := hg.detect hb hne
    exact ⟨i,FC.proj G x,hi,by rwa [hd]⟩

theorem harmonic_descent [Fact (1 ≤ p)] (hp : 1 ≤ p.toReal)
    (hne : Nontrivial (ReducedLp G p)) (hg : Generates μ step)
    (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G) (hr : p.toReal < r.toReal) :
    (FC.centre G : Set G).Finite ∧ (∀ x : FC.Q G, x ≠ 1 → (FC.orbit x).Infinite) ∧
    OrdinaryDecay μ (FC.proj G ∘ step) (theta G) ∧
    ∃ b : FC.Q G → FC.Q G → ℝ, RegularCocycle b ∧
      (∀ x, ∑ i, μ.w i * b (FC.proj G (step i)) x = 0) ∧
      (∀ g, Memℓp (b g) r) ∧ (∃ i x, 0 < μ.w i ∧ b (FC.proj G (step i)) x ≠ 0) := by
  obtain ⟨heat,h⟩ := regular_harmonic_replacement hp hne hg hn
  obtain ⟨b,hb,hh,hm,hne⟩ := h r hr
  obtain ⟨hf,hi,_,hb',hh',hm',hne',_⟩ := finite_fc_descent hg (r:=r) (by linarith) hb hh hm hne
  exact ⟨hf,hi,heat.quotient hf,FC.down b,hb',hh',hm',hne'⟩

end GroupBetti.MW
