-- group-betti/GroupBetti/VBase.lean
import GroupBetti.FourierSubgroup
import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-! # The standard representation. -/
noncomputable section
namespace GroupBetti.MW.VN
open scoped lp Classical
variable {G : Type*} [Group G]
abbrev V (G : Type*) := ℓ²(G,ℂ)
abbrev Op (G : Type*) := V G →L[ℂ] V G
def e (g : G) : V G := lp.single 2 g 1
def vec (a : Op G) : V G := a (e 1)
def lhs (g : G) : Op G :=
  LinearIsometry.toContinuousLinearMap
    (⟨⟨⟨Burnside.leftRegular G ℂ g,fun _ _ => map_add _ _ _⟩,
      by intro c v; apply lp.ext; funext; rfl⟩,fun v => (Burnside.leftRegular G ℂ g).norm_map v⟩ :
      V G →ₗᵢ[ℂ] V G)

theorem lhs_apply (g : G) (v : V G) (x : G) : lhs g v x = v (g⁻¹*x) := rfl
def InLG (a : Op G) := ∀ g h : G, a (e g) h = vec a (h*g⁻¹)
def atOne : Op G →ₗ[ℂ] V G := ⟨⟨vec,fun _ _ => rfl⟩,fun _ _ => rfl⟩
def columns (N : VonNeumannAlgebra (V G)) := Submodule.map atOne N.toStarSubalgebra.toSubalgebra.toSubmodule
def space (N : VonNeumannAlgebra (V G)) : Submodule ℂ (V G) :=
  (columns N).topologicalClosure

def translate (u : G) (a : Op G) : Op G := lhs u * a * lhs u⁻¹
def Stable (K : Subgroup G) (N : VonNeumannAlgebra (V G)) :=
  ∀ u ∈ K, ∀ a ∈ N, translate u a ∈ N
def Standard (N : VonNeumannAlgebra (V G)) := ∀ a ∈ N, InLG a
def trunc (a : Op G) (E : Finset G) : Op G := ∑ x ∈ E, (vec a x) • lhs x
end GroupBetti.MW.VN
