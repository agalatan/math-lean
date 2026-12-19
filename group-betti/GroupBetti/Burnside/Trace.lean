-- group-betti/GroupBetti/Burnside/Trace.lean
import GroupBetti.Burnside.FreeBurnside
import GroupBetti.Burnside.Vanishing

/-! # Vanishing of the harmonic trace -/

noncomputable section

/-! The harmonic projection formula for the first ℓ²-Betti number. -/

namespace GroupBetti.Burnside
open scoped lp RealInnerProductSpace
variable {G : Type*} [Group G]

theorem harmonicProjection_zero {m : ℕ} (hm : 0 < m) (hexp : ∀ g : G, g ^ m = 1)
    (S : Finset G) (h1 : 1 ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) :
    harmonicProjection S = 0 := by
  classical
  have hsub : Submodule.span ℝ (harmonicTuples S) ≤ (⊥ : Submodule ℝ (EdgeSpace S)) := by
    refine Submodule.span_le.mpr ?_
    rintro z ⟨b, hb, hh, rfl⟩
    have hz : b = 0 := funext (harmonic_regular_zero hm hexp h1 hsym hgen hb hh)
    rw [SetLike.mem_coe, Submodule.mem_bot]
    ext s
    simp [hz]
  have hzero := bot_unique hsub
  ext1 x
  have hmem : harmonicProjection S x ∈ (Submodule.span ℝ (harmonicTuples S)).topologicalClosure := by
    unfold harmonicProjection
    exact Submodule.starProjection_apply_mem _ _
  rw [hzero] at hmem
  change harmonicProjection S x ∈ closure ((⊥ : Submodule ℝ (EdgeSpace S)) : Set (EdgeSpace S)) at hmem
  simpa using hmem

theorem harmonicTrace_zero {m : ℕ} (hm : 0 < m) (hexp : ∀ g : G, g ^ m = 1)
    (S : Finset G) (h1 : 1 ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) : harmonicTrace S = 0 := by
  classical
  simp [harmonicTrace, harmonicProjection_zero hm hexp S h1 hsym hgen]

theorem betaOne_zero [Group.FG G] {m : ℕ} (hm : 0 < m) (hexp : ∀ g : G, g ^ m = 1) :
    betaOne G = 0 := by
  obtain ⟨h1,hs,hg⟩ := (exists_symmetric_generators G).choose_spec
  exact harmonicTrace_zero hm hexp _ h1 hs hg

theorem betaOne_free (d m : ℕ) (hm : 0 < m) : betaOne (FreeBurnside d m) = 0 :=
  betaOne_zero hm (FreeBurnside.pow_eq_one d m)

theorem betaOne_B25 : betaOne (FreeBurnside 2 5) = 0 :=
  betaOne_free 2 5 (by decide)

end GroupBetti.Burnside

end
