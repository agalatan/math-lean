-- group-betti/GroupBetti/Hilbert/Cohomology.lean
import GroupBetti.Statement.Expansion
import GroupBetti.Statement.Hilbert
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Coboundaries and the reduced quotient for orthogonal representations -/

noncomputable section
namespace GroupBetti.Hilbert
open Filter
open scoped RealInnerProductSpace
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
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

end GroupBetti.Hilbert

/-! ## Reduced cohomology -/

namespace GroupBetti.Hilbert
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

end GroupBetti.Hilbert

end
