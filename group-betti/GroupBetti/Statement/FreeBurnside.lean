-- group-betti/GroupBetti/Statement/FreeBurnside.lean
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # The ordinary free Burnside group
The defining subgroup uses all powers of words in the free group.
No finiteness or residual finiteness enters the definition or its universal property.
-/

noncomputable section
namespace GroupBetti.Burnside

/-- All defining relators as a normal subgroup of the free group. -/
abbrev powerRelations (r p : ℕ) : Subgroup (FreeGroup (Fin r)) :=
  Subgroup.normalClosure (Set.range (fun w : FreeGroup (Fin r) => w ^ p))

/-- The free Burnside group of rank r and exponent dividing p. -/
abbrev FreeBurnside (r p : ℕ) := FreeGroup (Fin r) ⧸ powerRelations r p

end GroupBetti.Burnside
