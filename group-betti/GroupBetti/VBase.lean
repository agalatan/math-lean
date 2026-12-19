-- group-betti/GroupBetti/VBase.lean
import GroupBetti.FourierExtract
import GroupBetti.Statement.VonNeumann

/-! # The standard representation. -/
noncomputable section
namespace GroupBetti.MW.VN
open scoped lp Classical
variable {G : Type*} [Group G]
theorem lhs_apply (g : G) (v : V G) (x : G) : lhs g v x = v (g⁻¹*x) := rfl
def InLG (a : Op G) := ∀ g h : G, a (e g) h = vec a (h*g⁻¹)
def Standard (N : VonNeumannAlgebra (V G)) := ∀ a ∈ N, InLG a
def trunc (a : Op G) (E : Finset G) : Op G := ∑ x ∈ E, (vec a x) • lhs x
end GroupBetti.MW.VN
