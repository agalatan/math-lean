-- group-betti/GroupBetti/Statement/Girth.lean
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.List.Chain

/-! # Signed words and the marked generating triple -/
namespace GroupBetti.MW.Girth
variable {G ι : Type*} [Group G]

/-- Words on an arbitrary alphabet. True is the positive orientation. -/
def Adj (x y : ι × Bool) : Prop := x.1 ≠ y.1 ∨ x.2 = y.2

def eval (s : ι → G) : List (ι × Bool) → G
  | [] => 1
  | (i, true) :: w => s i * eval s w
  | (i, false) :: w => (s i)⁻¹ * eval s w

/-- The l+1 generators of the corollary, indexed by none and some i. -/
def shifted {l : ℕ} (s : Fin l → G) (Y : G) (q : ℕ) : Option (Fin l) → G
  | none => Y ^ q
  | some i => s i * Y ^ (i.val + 1)

def pair (a b : G) (i : Fin 2) := if i = 0 then a else b

/-- The entries are Y³, aY and bY². -/
def triple (a b Y : G) : Option (Fin 2) → G := shifted (pair a b) Y 3

end GroupBetti.MW.Girth
