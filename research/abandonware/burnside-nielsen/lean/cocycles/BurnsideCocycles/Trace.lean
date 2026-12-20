-- BurnsideCocycles/Trace.lean
import BurnsideCocycles.Vanishing
import BurnsideCocycles.FreeBurnside

/-! The harmonic projection formula for the first ℓ²-Betti number. -/
noncomputable section
namespace Burnside
open scoped lp RealInnerProductSpace
variable {G : Type*} [Group G]

abbrev EdgeSpace (S : Finset G) := PiLp 2 (fun _ : S => ℓ²(G,ℝ))

/-- Generator tuples of regular harmonic cocycles. -/
def harmonicTuples (S : Finset G) : Set (EdgeSpace S) :=
  {z | ∃ b : G → ℓ²(G,ℝ), Cocycle (regular G) b ∧ (∑ s ∈ S, b s) = 0 ∧
    z = WithLp.toLp 2 (fun s : S => b s)}

/-- The projection uses the closed linear span, even for an arbitrary finite set. -/
def harmonicProjection (S : Finset G) : EdgeSpace S →L[ℝ] EdgeSpace S :=
  let V := Submodule.span ℝ (harmonicTuples S)
  have : CompleteSpace V.topologicalClosure :=
    V.isClosed_topologicalClosure.completeSpace_coe
  V.topologicalClosure.starProjection

/-- The diagonal trace at the identity, with one summand per generator.
For a symmetric generating set this is the harmonic formula for β₁⁽²⁾. -/
def harmonicTrace (S : Finset G) : ℝ := by
  classical
  exact ∑ s : S,
    let e : EdgeSpace S := WithLp.toLp 2 (fun t : S =>
      if t = s then lp.single 2 (1 : G) (1 : ℝ) else 0)
    ⟪harmonicProjection S e, e⟫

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

/-- A choice of the generator set is internal to the definition. -/
def betaOne (G : Type*) [Group G] [Group.FG G] : ℝ :=
  harmonicTrace (exists_symmetric_generators G).choose

theorem betaOne_zero [Group.FG G] {m : ℕ} (hm : 0 < m) (hexp : ∀ g : G, g ^ m = 1) :
    betaOne G = 0 := by
  obtain ⟨h1,hs,hg⟩ := (exists_symmetric_generators G).choose_spec
  exact harmonicTrace_zero hm hexp _ h1 hs hg

theorem betaOne_free (d m : ℕ) (hm : 0 < m) : betaOne (FreeBurnside d m) = 0 :=
  betaOne_zero hm (FreeBurnside.pow_eq_one d m)

theorem betaOne_B25 : betaOne (FreeBurnside 2 5) = 0 :=
  betaOne_free 2 5 (by decide)

end Burnside
