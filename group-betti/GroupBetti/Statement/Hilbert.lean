-- group-betti/GroupBetti/Statement/Hilbert.lean
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.GroupTheory.Finiteness

/-! # Hilbert cocycles, regular coefficients and the harmonic trace -/

noncomputable section

namespace GroupBetti.Hilbert
open Filter
open scoped RealInnerProductSpace
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
abbrev Rep (G E : Type*) [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  G →* (E ≃ₗᵢ[ℝ] E)
def Cocycle (π : Rep G E) (b : G → E) : Prop :=
  ∀ g h : G, b (g * h) = b g + π g (b h)

end GroupBetti.Hilbert

/-! ## Left translation on square-summable functions -/

namespace GroupBetti.Hilbert
open Filter
open scoped ENNReal lp RealInnerProductSpace Topology

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem posTwo : 0 < (2 : ℝ≥0∞).toReal := by
  rw [ENNReal.toReal_ofNat]
  exact zero_lt_two

private def shift (g : G) (v : ℓ²(G, E)) : ℓ²(G, E) :=
  ⟨fun i => v (g⁻¹ * i), by
    refine (memℓp_gen_iff posTwo).mpr ?_
    exact ((Equiv.mulLeft g⁻¹).summable_iff).mpr ((lp.memℓp v).summable posTwo)⟩

omit [InnerProductSpace ℝ E] in
private theorem shift_apply (g : G) (v : ℓ²(G,E)) (i : G) :
    shift g v i = v (g⁻¹ * i) := rfl

private def shiftIso (g : G) : ℓ²(G,E) ≃ₗᵢ[ℝ] ℓ²(G,E) where
  toFun := shift g
  invFun := shift g⁻¹
  left_inv v := by
    apply lp.ext
    funext i
    simp [shift_apply]
  right_inv v := by
    apply lp.ext
    funext i
    simp [shift_apply]
  map_add' v w := by
    apply lp.ext
    funext i
    rfl
  map_smul' c v := by
    apply lp.ext
    funext i
    rfl
  norm_map' v := by
    rw [lp.norm_eq_tsum_rpow posTwo, lp.norm_eq_tsum_rpow posTwo v]
    congr 1
    exact (Equiv.mulLeft g⁻¹).tsum_eq (fun i => ‖v i‖ ^ (2 : ℝ≥0∞).toReal)

/-- Left translation, with values in any real inner product space. -/
def leftRegular (G E : Type*) [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Rep G ℓ²(G,E) where
  toFun := shiftIso
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro v
    apply lp.ext
    funext i
    change shift (1 : G) v i = v i
    rw [shift_apply, inv_one, one_mul]
  map_mul' g h := by
    apply LinearIsometryEquiv.ext
    intro v
    apply lp.ext
    funext i
    change shift (g*h) v i = shift g (shift h v) i
    simp [shift_apply, mul_assoc]

/-- The real left regular representation. -/
abbrev regular (G : Type*) [Group G] : Rep G ℓ²(G,ℝ) := leftRegular G ℝ

end GroupBetti.Hilbert
namespace GroupBetti.Hilbert

/-- Every finitely generated group admits a symmetric set of steps with a loop. -/
theorem exists_symmetric_generators (G : Type*) [Group G] [Group.FG G] :
    ∃ S : Finset G, 1 ∈ S ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧ Subgroup.closure (↑S : Set G) = ⊤ := by
  classical
  obtain ⟨_, T, _, ht⟩ := Group.fg_iff'.mp (inferInstance : Group.FG G)
  let S := insert 1 (T ∪ T.image Inv.inv)
  refine ⟨S, Finset.mem_insert_self _ _, ?_, ?_⟩
  · intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · rw [inv_one]; exact Finset.mem_insert_self _ _
    apply Finset.mem_insert_of_mem
    rcases Finset.mem_union.mp hs with hs | hs
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem Inv.inv hs)
    obtain ⟨t, ht', rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_union_left _ (by simpa using ht')
  · apply top_unique
    rw [← ht]
    exact Subgroup.closure_mono (fun _ hx =>
      Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))

end GroupBetti.Hilbert
/-! ## The harmonic trace -/

namespace GroupBetti.Hilbert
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
The public results use positivity, independent of the symmetric generating set. -/
def harmonicTrace (S : Finset G) : ℝ := by
  classical
  exact ∑ s : S,
    let e : EdgeSpace S := WithLp.toLp 2 (fun t : S =>
      if t = s then lp.single 2 (1 : G) (1 : ℝ) else 0)
    ⟪harmonicProjection S e, e⟫

/-- Harmonic trace for one chosen marking. Numerical identification with a homological Betti number is outside this formalization. -/
def chosenTrace (G : Type*) [Group G] [Group.FG G] : ℝ :=
  harmonicTrace (exists_symmetric_generators G).choose

end GroupBetti.Hilbert

end
