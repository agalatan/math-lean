-- group-betti/GroupBetti/Statement/VonNeumann.lean
import GroupBetti.Statement.Hilbert
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! # The standard representation and invariant random subalgebras

The algebra of a subgroup is the bicommutant of its left translations
on the ambient Hilbert space. Measurability is expressed using the
columns of operator balls and the matrix coefficients of projections.
-/
noncomputable section
namespace GroupBetti.MW.VN
open MeasureTheory
open scoped lp Classical Pointwise
variable {G : Type*} [Group G]

abbrev V (G : Type*) := ℓ²(G,ℂ)
abbrev Op (G : Type*) := V G →L[ℂ] V G
def e (g : G) : V G := lp.single 2 g 1
def vec (a : Op G) : V G := a (e 1)
def lhs (g : G) : Op G :=
  LinearIsometry.toContinuousLinearMap
    (⟨⟨⟨Hilbert.leftRegular G ℂ g,fun _ _ => map_add _ _ _⟩,
      by intro c v; apply lp.ext; funext; rfl⟩,fun v => (Hilbert.leftRegular G ℂ g).norm_map v⟩ :
      V G →ₗᵢ[ℂ] V G)

def atOne : Op G →ₗ[ℂ] V G := ⟨⟨vec,fun _ _ => rfl⟩,fun _ _ => rfl⟩
def columns (N : VonNeumannAlgebra (V G)) := Submodule.map atOne N.toStarSubalgebra.toSubalgebra.toSubmodule
def space (N : VonNeumannAlgebra (V G)) : Submodule ℂ (V G) :=
  (columns N).topologicalClosure

def translate (u : G) (a : Op G) : Op G := lhs u * a * lhs u⁻¹
def Stable (K : Subgroup G) (N : VonNeumannAlgebra (V G)) :=
  ∀ u ∈ K, ∀ a ∈ N, translate u a ∈ N

def subgroupCommutant (H : Subgroup G) : VonNeumannAlgebra (V G) where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ (lhs '' (H : Set G))
  centralizer_centralizer' := by
    let A := StarSubalgebra.centralizer ℂ (lhs '' (H : Set G))
    change Set.centralizer (Set.centralizer (A : Set (Op G))) = (A : Set (Op G))
    unfold A
    rw [StarSubalgebra.coe_centralizer,Set.centralizer_centralizer_centralizer]

/-- The copy of the subgroup algebra on ℓ²(G). -/
def groupVN (H : Subgroup G) : VonNeumannAlgebra (V G) :=
  (subgroupCommutant H).commutant

def prj (N : VonNeumannAlgebra (V G)) (w : G) : V G := by
  have : IsClosed (space N : Set (V G)) := (columns N).isClosed_topologicalClosure
  have : CompleteSpace (space N) := IsClosed.completeSpace_coe
  exact (space N).starProjection (e w)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The acting subgroup need not be the whole ambient group. -/
structure RandomVN (G : Type*) [Group G] (P : Measure Ω) (K : Subgroup G) where
  N : Ω → VonNeumannAlgebra (V G)
  sub : ∀ ω, N ω ≤ groupVN (⊤ : Subgroup G)
  T : K → Ω → Ω
  one : ∀ ω, T 1 ω = ω
  mul : ∀ x y ω, T (x*y) ω = T x (T y ω)
  mp : ∀ x, MeasurePreserving (T x) P P
  equiv : ∀ x ω a, a ∈ N ω → translate (x : G) a ∈ N (T x ω)
  hits : ∀ (k : ℕ) (U : Set (V G)), IsOpen U →
    MeasurableSet {ω | ∃ a ∈ N ω, ‖a‖ ≤ k ∧ vec a ∈ U}
  measurable : ∀ w z, Measurable (fun ω => ‖prj (N ω) w z‖ ^ 2)

/-- Classification of a fixed algebra, including its normalizing subgroup. -/
def FixedRigidity (K : Subgroup G) (N : VonNeumannAlgebra (V G)) : Prop :=
  ∃! J : Subgroup G, K ≤ Subgroup.normalizer (J : Set G) ∧ N = groupVN J

/-- A random sample is a group algebra. Its subgroup can depend on the sample. -/
def RandomRigidity {P : Measure Ω} {K : Subgroup G} (B : RandomVN G P K) : Prop :=
  ∀ᵐ ω ∂P, ∃! J : Subgroup G, B.N ω = groupVN J

/-- The relative commutant inside the ambient group algebra is scalar. -/
def ScalarCommutant (N : VonNeumannAlgebra (V G)) : Prop :=
  ∀ a ∈ groupVN (⊤ : Subgroup G), a ∈ N.commutant → a ∈ groupVN (⊥ : Subgroup G)

end GroupBetti.MW.VN
