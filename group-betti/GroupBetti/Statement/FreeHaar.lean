-- group-betti/GroupBetti/Statement/FreeHaar.lean
import GroupBetti.Statement.FreeFactors
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.FreeGroup.Basic

/-! # Joint moments with coefficients in the entire group von Neumann algebra

The model is the regular representation of G ∗ F(I). In particular
F(Unit) is the infinite cyclic group. Each letter is either an arbitrary
element of L(G), or a variable with a sign. Every *-monomial has this form
because coefficients are closed under adjoints.
-/
noncomputable section
namespace GroupBetti.MW.VN
open Filter Monoid.Coprod
open scoped Topology

variable {G H I : Type*} [Group G] [Group H]

abbrev Coeff (G : Type*) [Group G] := ↥(groupVN (⊤ : Subgroup G))
abbrev Token (G I : Type*) [Group G] := Coeff G ⊕ (I × Bool)

/-- A positive sign denotes the unitary, a negative sign its adjoint. -/
def letterOp (j : Op G → Op H) (X : I → H) : Token G I → Op H
  | .inl a => j a.val
  | .inr (i,b) => if b then lhs (X i) else star (lhs (X i))

def wordOp (j : Op G → Op H) (X : I → H) (w : List (Token G I)) : Op H :=
  (w.map (letterOp j X)).prod

/-- Finite linear combinations of signed words with arbitrary bounded
group von Neumann algebra coefficients. -/
abbrev PolynomialWords (G I : Type*) [Group G] := List (ℂ × List (Token G I))

def polyOp (j : Op G → Op H) (X : I → H) (P : PolynomialWords G I) : Op H :=
  (P.map (fun t => t.1 • wordOp j X t.2)).sum

/-- The canonical subgroup copy is specified by its Fourier coefficients
and support. Its restriction to the group von Neumann algebra is onto the subgroup algebra. -/
def GroupCopy (i : G →* H) (j : Op G →⋆ₐ[ℂ] Op H) : Prop :=
  Function.Injective j ∧ (∀ g, j (lhs g) = lhs (i g)) ∧
  (∀ a : Coeff G,
    j a.val ∈ groupVN i.range ∧ ∀ g, vec (j a.val) (i g) = vec a.val g) ∧
  ∀ b ∈ groupVN i.range, ∃ a : Coeff G, j a.val = b

/-- One embedding works for every word with arbitrary fixed coefficients.
The target variables are the canonical generators of the free factor.
Their nonzero powers have trace zero. Every strict lower bound on
the limiting operator norm holds eventually along the sequence. -/
def RealizesMoments (X : ℕ → I → G)
    (j : Op G →⋆ₐ[ℂ] Op (Monoid.Coprod G (FreeGroup I))) : Prop :=
    GroupCopy inl j ∧
    (∃ r : Op (FreeGroup I) →⋆ₐ[ℂ] Op (Monoid.Coprod G (FreeGroup I)), GroupCopy inr r) ∧
    FreelyGenerate (groupVN (inl : G →* Monoid.Coprod G (FreeGroup I)).range)
      (groupVN (inr : FreeGroup I →* Monoid.Coprod G (FreeGroup I)).range) ∧
    (∀ i : I, ∀ m : ℤ, m ≠ 0 →
      vec (lhs ((inr (FreeGroup.of i) : Monoid.Coprod G (FreeGroup I)) ^ m)) 1 = 0) ∧
    ∀ P : PolynomialWords G I,
      let A := fun n => polyOp id (X n) P
      let B := polyOp j (fun i => inr (FreeGroup.of i)) P
      Tendsto (fun n => vec (A n) 1) atTop (𝓝 (vec B 1)) ∧
        ∀ r : ℝ, r < ‖B‖ → ∀ᶠ n in atTop, r < ‖A n‖

def FreeMoments (X : ℕ → I → G) : Prop :=
  ∃ j, RealizesMoments X j

/-- The same sequence in N realizes every joint *-moment with L(G). -/
def HasFreeHaarLimit (N : VonNeumannAlgebra (V G)) : Prop :=
  ∃ v : ℕ → G, (∀ n, lhs (v n) ∈ N) ∧ FreeMoments (fun n (_ : Unit) => v n)

end GroupBetti.MW.VN
