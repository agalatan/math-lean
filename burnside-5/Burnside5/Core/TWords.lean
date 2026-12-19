-- Burnside5/Core/TWords.lean
import Burnside5.Core.SquareIndex

namespace Burnside5

namespace Burnside.TC
abbrev Word := List ℕ
def invL (i : ℕ) := if i%2=0 then i+1 else i-1
variable {G : Type*} [Group G]
def letter (f : ℕ → G) (i : ℕ) := if i%2 = 0 then f (i/2) else (f (i/2))⁻¹
def eval (f : ℕ → G) (w : Word) := (w.map (letter f)).prod
abbrev Arrow := ℕ × ℕ × ℕ
def asWord (i : ℕ) : Word := if i = 8 then [] else [i]
def Sound (f : ℕ → G) (H : Subgroup G) (r : ℕ → Word) (e : Arrow) : Prop :=
  Square.Certificate.Edge H (eval f (r e.1)) (eval f (asWord e.2.1)) (eval f (r e.2.2))
end Burnside.TC

end Burnside5
