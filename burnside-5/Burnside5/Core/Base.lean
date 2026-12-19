-- Burnside5/Core/Base.lean
import Mathlib.Tactic.Group
import Mathlib.Algebra.Group.Equiv.Basic

namespace Burnside5

namespace Burnside
variable {G : Type*} [Group G]
def Five (G : Type*) [Group G] : Prop := ∀ g : G, g ^ 5 = 1
def cj (a b : G) : G := b⁻¹ * a * b
def cm (a b : G) : G := a⁻¹ * cj a b
def mid (a b : G) : G := (a * b⁻¹)^2 * a
def proj (f : G → G) (a : G) := mid a (f a)
end Burnside

end Burnside5
