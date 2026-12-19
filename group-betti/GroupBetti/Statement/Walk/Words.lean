-- group-betti/GroupBetti/Statement/Walk/Words.lean
import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.List.Chain
import Mathlib.Data.Set.Defs

/-! # Reduced mixed words

A letter records its preceding coefficient, its variable and its sign.
The last coefficient is supplied separately to `read`.
-/
namespace GroupBetti.MW
variable {G I : Type*} [Group G]

abbrev Letter (G I : Type*) := G × I × Bool

/-- Adjacent variable occurrences can be inverse only across a nonidentity
coefficient. The coefficient on the right occurrence is the one between them. -/
def Linked (u v : Letter G I) : Prop :=
  v.1 ≠ 1 ∨ u.2.1 ≠ v.2.1 ∨ u.2.2 = v.2.2

def signed (X : I → G) (l : Letter G I) : G :=
  if l.2.2 then X l.2.1 else (X l.2.1)⁻¹

def part (X : I → G) (l : Letter G I) : G := l.1 * signed X l

def read (X : I → G) (z : G) (w : List (Letter G I)) : G :=
  (w.map (part X)).prod * z

/-- Uniform avoidance up to a bound on the number of variable occurrences. -/
def Avoid (X : I → G) (A : Set G) (N : ℕ) : Prop :=
  ∀ (w : List (Letter G I)) (z : G), w ≠ [] → w.length ≤ N → w.IsChain Linked →
    (∀ x ∈ w, x.1 ∈ A) → z ∈ A → read X z w ≠ 1

end GroupBetti.MW
