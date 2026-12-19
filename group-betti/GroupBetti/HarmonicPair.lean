-- group-betti/GroupBetti/HarmonicPair.lean
import GroupBetti.HarmonicReplacement

/-! # The two harmonic cocycles as elements of the Banach-valued cocycle spaces -/
namespace GroupBetti.MW
open HeatTransfer
open scoped ENNReal Classical

variable {G Ω : Type*} [Group G] [Fintype Ω] {μ : Overlap.Law Ω}
    {step : Ω → G} {p r : ℝ≥0∞} [Fact (1 ≤ r)]

theorem typed_harmonic {b : G → G → ℝ} (hb : RegularCocycle b)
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

end GroupBetti.MW
