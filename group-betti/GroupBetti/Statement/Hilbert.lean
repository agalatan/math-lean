-- group-betti/GroupBetti/Statement/Hilbert.lean
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.IsLUB

/-! # Hilbert cocycles, regular coefficients and the harmonic trace -/

noncomputable section

namespace GroupBetti.Burnside
open Filter
open scoped RealInnerProductSpace
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
abbrev Rep (G E : Type*) [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  G →* (E ≃ₗᵢ[ℝ] E)
def Cocycle (π : Rep G E) (b : G → E) : Prop :=
  ∀ g h : G, b (g * h) = b g + π g (b h)
def Mixing (π : Rep G E) : Prop :=
  ∀ v w : E, Tendsto (fun g : G => ⟪π g v, w⟫) cofinite (nhds 0)
def Proper (b : G → E) : Prop :=
  ∀ C : ℝ, {g : G | ‖b g‖ ≤ C}.Finite
def IsInner (π : Rep G E) (b : G → E) : Prop :=
  ∃ v : E, ∀ g : G, b g = v - π g v

/-- A cocycle is almost inner when it can be approximated uniformly on each
finite set by a coboundary. -/
def AlmostInner (π : Rep G E) (b : G → E) : Prop :=
  ∀ K : Finset G, ∀ ε : ℝ, 0 < ε → ∃ v : E, ∀ g ∈ K, ‖b g - (v - π g v)‖ < ε

/-- A test coefficient may have its own exponent of summability. -/
def FiniteMoment (π : Rep G E) (ξ : E) : Prop :=
  ∃ q : ℕ, Summable (fun g : G => |⟪π g ξ, ξ⟫| ^ (q + 1))

end GroupBetti.Burnside

/-! ## Reduced cohomology -/

namespace GroupBetti.Burnside
open Filter Topology
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Linear space of crossed homomorphisms, with the subspace topology from E^G. -/
def cocycles (π : Rep G E) : Submodule ℝ (G → E) where
  carrier := {b | Cocycle π b}
  zero_mem' := by intro g h; simp
  add_mem' := by
    intro b c (hb : Cocycle π b) (hc : Cocycle π c) g h
    simp only [Pi.add_apply, hb g h, hc g h, map_add]
    abel
  smul_mem' := by
    intro r b (hb : Cocycle π b) g h
    simp only [Pi.smul_apply, hb g h, smul_add, map_smul]

/-- The linear coboundary map with the fixed-point sign convention. -/
def coboundary (π : Rep G E) : E →ₗ[ℝ] cocycles π where
  toFun v := ⟨fun g => v - π g v, by
    intro g h
    dsimp only
    rw [map_mul, map_sub]
    change v - π g (π h v) = _
    abel⟩
  map_add' v w := by
    apply Subtype.ext
    funext g
    change v + w - π g (v + w) = (v - π g v) + (w - π g w)
    rw [map_add]
    abel
  map_smul' r v := by
    apply Subtype.ext
    funext g
    change r • v - π g (r • v) = r • (v - π g v)
    rw [map_smul, smul_sub]

abbrev ReducedH1 (π : Rep G E) :=
  (cocycles π) ⧸ (LinearMap.range (coboundary π)).topologicalClosure

end GroupBetti.Burnside

/-! ## Left translation on square-summable functions -/

namespace GroupBetti.Burnside
open Filter
open scoped ENNReal lp RealInnerProductSpace Topology

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem posTwo : 0 < (2 : ℝ≥0∞).toReal := by
  rw [ENNReal.toReal_ofNat]
  positivity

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
    simp [shift_apply]
  map_mul' g h := by
    apply LinearIsometryEquiv.ext
    intro v
    apply lp.ext
    funext i
    change shift (g*h) v i = shift g (shift h v) i
    simp [shift_apply, mul_assoc]

/-- The real left regular representation. -/
abbrev regular (G : Type*) [Group G] : Rep G ℓ²(G,ℝ) := leftRegular G ℝ

end GroupBetti.Burnside

/-! ## Expansion and finite generating sets -/

namespace GroupBetti.Burnside
open scoped Pointwise
variable {G : Type*} [Group G] [DecidableEq G]

def Expands (S : Finset G) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ A : Finset G, (1+ε) * (A.card : ℝ) ≤ ((S * A).card : ℝ)

end GroupBetti.Burnside

namespace GroupBetti.Burnside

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

end GroupBetti.Burnside

/-! ## The ordinary free Burnside group
The defining subgroup uses all powers of words in the free group.
No finiteness or residual finiteness enters the definition or its universal property.
-/

namespace GroupBetti.Burnside

/-- All defining relators as a normal subgroup of the free group. -/
abbrev powerRelations (r p : ℕ) : Subgroup (FreeGroup (Fin r)) :=
  Subgroup.normalClosure (Set.range (fun w : FreeGroup (Fin r) => w ^ p))

/-- The free Burnside group of rank r and exponent dividing p. -/
abbrev FreeBurnside (r p : ℕ) := FreeGroup (Fin r) ⧸ powerRelations r p

namespace FreeBurnside

/-- The images of the free generators. -/
def gen (r p : ℕ) (i : Fin r) : FreeBurnside r p :=
  QuotientGroup.mk' (powerRelations r p) (FreeGroup.of i)

end FreeBurnside
end GroupBetti.Burnside

/-! ## The harmonic trace -/

namespace GroupBetti.Burnside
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
def betaOne (G : Type*) [Group G] [Group.FG G] : ℝ :=
  harmonicTrace (exists_symmetric_generators G).choose

end GroupBetti.Burnside

end
