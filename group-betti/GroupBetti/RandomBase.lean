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

end GroupBetti.MW.VN
