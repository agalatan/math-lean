-- group-betti/GroupBetti/HarmonicPair.lean
import GroupBetti.HarmonicReplacement

/-! # The two harmonic cocycles as elements of the Banach-valued cocycle spaces -/
namespace GroupBetti.MW
open HeatTransfer
open scoped ENNReal Classical

variable {G Ω : Type*} [Group G] [Fintype Ω] {μ : Overlap.Law Ω}
    {step : Ω → G} {p r : ℝ≥0∞} [Fact (1 ≤ r)]

private theorem typed_harmonic {b : G → G → ℝ} (hb : RegularCocycle b)
    (hh : ∀ x, ∑ i, μ.w i * b (step i) x = 0)
    (hm : ∀ g, Memℓp (b g) r) (hne : ∃ g x, b g x ≠ 0) :
    ∃ B : lpCocycles G r, B ≠ 0 ∧ (∑ i, μ.w i • B.val (step i)) = 0 ∧
      ∀ g x, B.val g x = b g x := by
  let B : lpCocycles G r := ⟨fun g => ⟨b g,hm g⟩,by
    intro g h
    apply lp.ext
    funext x
    exact hb g h x⟩
  refine ⟨B,?_,?_,fun _ _ => rfl⟩
  · intro he
    obtain ⟨g,x,hx⟩ := hne
    exact hx (congrArg (fun c : lpCocycles G r => c.val g x) he)
  · apply lp.ext
    funext x
    simp only [lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
      lp.coeFn_zero,Pi.zero_apply]
    exact hh x

/-- Lemmas 4 and 5, including matching of the original and descended
nonzero cocycles and vanishing on the FC-centre. -/
theorem harmonic_pair [DecidableEq G] [Fact (1 ≤ p)] (hp : 1 ≤ p.toReal)
    (hne : Nontrivial (ReducedLp G p)) (hg : Generates μ step)
    (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G) (hr : p.toReal < r.toReal) :
    OrdinaryDecay μ step (theta G) ∧ OrdinaryDecay μ (FC.proj G ∘ step) (theta G) ∧
    (FC.centre G : Set G).Finite ∧ (∀ x : FC.Q G, x ≠ 1 → (FC.orbit x).Infinite) ∧
    ∃ (B : lpCocycles G r) (D : lpCocycles (FC.Q G) r), B ≠ 0 ∧ D ≠ 0 ∧
      (∑ i, μ.w i • B.val (step i)) = 0 ∧
      (∑ i, μ.w i • D.val (FC.proj G (step i))) = 0 ∧
      (∀ g ∈ FC.centre G, B.val g = 0) ∧
      (∀ g x, D.val (FC.proj G g) (FC.proj G x) = B.val g x) := by
  obtain ⟨heat,h⟩ := regular_harmonic_replacement hp hne hg hn
  obtain ⟨b,hb,hh,hm,hne⟩ := h r hr
  obtain ⟨hf,hi,hz,hb',hh',hm',⟨i,x,_,hne'⟩,hd⟩ :=
    finite_fc_descent hg (r:=r) (by linarith) hb hh hm hne
  obtain ⟨B,hB,hBh,hBe⟩ := typed_harmonic hb hh hm hne
  obtain ⟨D,hD,hDh,hDe⟩ := typed_harmonic (step:=FC.proj G ∘ step) (μ:=μ)
    hb' hh' hm' ⟨FC.proj G (step i),x,hne'⟩
  refine ⟨heat,heat.quotient hf,hf,hi,B,D,hB,hD,hBh,hDh,?_,?_⟩
  · intro g h
    apply lp.ext
    funext y
    exact (hBe g y).trans (hz g h y)
  · intro g y
    rw [hDe,hd,hBe]

end GroupBetti.MW
