-- group-betti/GroupBetti/RandomBase.lean
import GroupBetti.ISR
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # Measurable fields of invariant random subalgebras -/
noncomputable section
namespace GroupBetti.MW.VN
open Filter MeasureTheory Fourier
open scoped ENNReal Classical Topology lp
variable {G : Type*} [Group G]

def size (n : ℕ) := 2^(n+1)
abbrev Idx (n : ℕ) := Fin (size n)
abbrev Ed (n : ℕ) := {ij : Idx n × Idx n // ij.1 ≠ ij.2}
def diffAt (Y : ∀ n, Idx n → G) (n : ℕ) (i : Ed n) := (Y n i.val.1)⁻¹ * Y n i.val.2

def Sparse (Y : ∀ n, Idx n → G) : Prop :=
  (∀ i : ∀ n, Ed n, Alternates (fun n => diffAt Y n (i n)) ∧
    Alternates (fun n => (diffAt Y n (i n))⁻¹)) ∧
  ∀ g h l : G, g ≠ 1 → h ≠ 1 → l ≠ 1 → (h,l) ≠ (g,g) →
    ∀ᶠ n in atTop, ∀ i : Ed n, Set.InjOn
      (Fourier.orbit (pair (diffAt Y n i) g g) (pair (diffAt Y n i) h l))
      ↑(Finset.range (size n ^ 4))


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
end GroupBetti.MW.VN
