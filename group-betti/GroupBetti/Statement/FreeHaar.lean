-- group-betti/GroupBetti/Statement/FreeHaar.lean
import GroupBetti.Statement.VonNeumann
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

/-- The canonical subgroup copy is specified by its Fourier coefficients
and support. These characterize each embedded operator uniquely. -/
def GroupCopy (i : G →* H) (j : Op G →⋆ₐ[ℂ] Op H) : Prop :=
  Function.Injective j ∧ (∀ g, j (lhs g) = lhs (i g)) ∧ ∀ a : Coeff G,
    j a.val ∈ groupVN i.range ∧ ∀ g, vec (j a.val) (i g) = vec a.val g

/-- One embedding works for every word with arbitrary fixed coefficients.
The target variables are the canonical generators of the free factor.
Their nonzero powers have trace zero. -/
def FreeMoments (X : ℕ → I → G) : Prop :=
  ∃ j : Op G →⋆ₐ[ℂ] Op (Monoid.Coprod G (FreeGroup I)),
    GroupCopy inl j ∧
    (∀ i : I, ∀ m : ℤ, m ≠ 0 →
      vec (lhs ((inr (FreeGroup.of i) : Monoid.Coprod G (FreeGroup I)) ^ m)) 1 = 0) ∧
    ∀ w : List (Token G I), Tendsto (fun n => vec (wordOp id (X n) w) 1) atTop
      (𝓝 (vec (wordOp j (fun i => inr (FreeGroup.of i)) w) 1))

/-- The same sequence in N realizes every joint *-moment with L(G). -/
def HasFreeHaarLimit (N : VonNeumannAlgebra (V G)) : Prop :=
  ∃ v : ℕ → G, (∀ n, lhs (v n) ∈ N) ∧ FreeMoments (fun n (_ : Unit) => v n)

end GroupBetti.MW.VN
