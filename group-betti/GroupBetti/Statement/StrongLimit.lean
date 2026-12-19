-- group-betti/GroupBetti/Statement/StrongLimit.lean
import GroupBetti.Statement.FreeHaar

/-! # Joint norm convergence with fixed reduced group C*-algebra coefficients

A polynomial is evaluated simultaneously at the sequence and at the free
tuple. The generated *-algebra allows arbitrary products, adjoints, sums and
complex scalars, with the same expression in both coordinates.
-/
noncomputable section
namespace GroupBetti.MW.VN
open Filter Monoid.Coprod
open scoped Topology
variable {G I : Type*} [Group G]

/-- The reduced group C*-algebra in its defining representation. -/
def reduced (G : Type*) [Group G] : Set (Op G) :=
  closure (Submodule.span ℂ (Set.range (lhs (G := G))) : Set (Op G))

def evaluations (X : ℕ → I → G) (j : Op G →⋆ₐ[ℂ] Op (Monoid.Coprod G (FreeGroup I))) :
    StarSubalgebra ℂ ((ℕ → Op G) × Op (Monoid.Coprod G (FreeGroup I))) :=
  StarAlgebra.adjoin ℂ
    (Set.range (fun i => ((fun n => lhs (X n i)), lhs (inr (FreeGroup.of i)))) ∪
      (fun a => ((fun _ => a), j a)) '' reduced G)

/-- One embedding works for all moments with von Neumann coefficients and
all norms with reduced C*-coefficients. The tuple may be empty. -/
def StrongLimit (X : ℕ → I → G) : Prop :=
  ∃ j, RealizesMoments X j ∧ ∀ z ∈ evaluations X j,
    Tendsto (fun n => ‖z.1 n‖) atTop (𝓝 ‖z.2‖)

end GroupBetti.MW.VN
