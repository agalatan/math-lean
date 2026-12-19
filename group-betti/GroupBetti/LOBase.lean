-- group-betti/GroupBetti/LOBase.lean
import GroupBetti.Dimension
import Mathlib.GroupTheory.FreeGroup.Basic

/-! # Finite marked models and power relations -/
noncomputable section
namespace GroupBetti.MW.LO
open BP Filter
open scoped Classical
abbrev F := FreeGroup Bool
def a : F := FreeGroup.of false
def b : F := FreeGroup.of true
abbrev Rules := Finset (F × ℕ)
structure Model (l : ℕ) where
  Q : Type
  [grp : Group Q]
  [fin : Finite Q]
  isp : IsPGroup l Q
  φ : F →* Q
attribute [instance] Model.grp Model.fin
variable {l : ℕ}
def Sat (D : Rules) (M : Model l) : Prop := ∀ r ∈ D, M.φ r.1 ^ r.2 = 1
def Exact (D : Rules) (M : Model l) : Prop := ∀ r ∈ D, orderOf (M.φ r.1) = r.2
def Forced (l : ℕ) (D : Rules) (w : F) := ∀ M : Model l, Sat D M → M.φ w = 1
def cost (D : Rules) := ∑ r ∈ D, 1 / (r.2:ℝ)

variable {Q : Type} [Group Q]
def Coc (φ : F →* Q) (c : F → H Q) :=
  ∀ (u v : F) (x : Q), c (u*v) x = c u x + c v ((φ u)⁻¹*x)
def Kills (D : Rules) (c : F → H Q) := ∀ r ∈ D, c (r.1 ^ r.2) = 0

def Good (φ : F →* Q) (D : Rules) (z : E Q) : Prop :=
  ∃ c : F → H Q, Coc φ c ∧ Kills D c ∧ c a = z.ofLp.1 ∧ c b = z.ofLp.2

end GroupBetti.MW.LO
