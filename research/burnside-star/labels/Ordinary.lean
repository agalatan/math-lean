-- codex-2f29
import Profiles

namespace Burnside5.Burnside.RootLabels
open Subgroup
abbrev F := FreeGroup Bool

def t : F := FreeGroup.of false
def c : F := FreeGroup.of true
def y : F := t ^ 2 * c * t⁻¹
def H := closure ({c,y} : Set F)

theorem powers_eq : N F = Free.relations := by
  apply le_antisymm
  · refine (closure_le _).mpr ?_
    rintro _ ⟨a, _, rfl⟩
    exact subset_normalClosure ⟨a,rfl⟩
  · apply normalClosure_le_normal
    rintro _ ⟨a,rfl⟩
    exact power a

theorem full : H ⊔ _root_.commutator F = ⊤ := by
  let q := Group.Abelianization.of (G := F)
  have hc : q c ∈ H.map q := ⟨c,subset_closure (by simp),rfl⟩
  have hy : q y ∈ H.map q := ⟨y,subset_closure (by simp),rfl⟩
  have ht : q t ∈ H.map q := by
    have e : q t = q y * (q c)⁻¹ := by
      simp only [y,map_mul,map_pow,map_inv]
      rw [mul_comm (q t ^ 2 * q c) (q t)⁻¹]
      group
    rw [e]
    exact mul_mem hy (inv_mem hc)
  rw [← Group.Abelianization.ker_of, ← Subgroup.comap_map_eq]
  apply top_unique
  rw [← FreeGroup.closure_range_of]
  apply (closure_le _).mpr
  rintro _ ⟨b,rfl⟩
  cases b
  · exact ht
  · exact hc

variable {Q : Type} [Group Q] [Finite Q]

/-- A finite ordinary Burnside group would make every finite profile visible,
by taking the normal core of the kernel of that profile in the free group. -/
theorem fill_of_finite (fin : Finite Free.B) (f : N F →* Q) (p : IsPGroup 5 Q)
    (z : N F) : ∃ w : N F, (w : F) ∈ fifths H ∧ f w = f z := by
  have : (N F).FiniteIndex := by
    rw [powers_eq]
    exact finiteIndex_of_finite_quotient
  let U := f.ker.map (N F).subtype
  have : U.FiniteIndex := by
    constructor
    unfold U
    rw [index_map_subtype]
    exact mul_ne_zero index_ne_zero_of_finite index_ne_zero_of_finite
  let π := QuotientGroup.mk' U.normalCore
  apply profile π f p H full _ z
  intro a b eq
  have e : (a ^ 5)⁻¹ * b ^ 5 ∈ U.normalCore :=
    QuotientGroup.eq.mp (show π (a ^ 5) = π (b ^ 5) by rw [map_pow, map_pow, eq])
  obtain ⟨w, hw, he⟩ := U.normalCore_le e
  have ew : w = (powRoot a)⁻¹ * powRoot b := Subtype.ext he
  change f w = 1 at hw
  rw [ew, map_mul, map_inv, inv_mul_eq_one] at hw
  exact hw

/-- One finite 5-group quotient of F⁵ on which H⁵ has smaller image
would settle the ordinary problem. No factoring through root labels is assumed. -/
theorem infinite_of_profile (f : N F →* Q) (p : IsPGroup 5 Q)
    (z : N F) (miss : ∀ w : N F, (w : F) ∈ fifths H → f w ≠ f z) :
    Infinite Free.B := by
  apply not_finite_iff_infinite.mp
  intro fin
  obtain ⟨w,hw,e⟩ := fill_of_finite fin f p z
  exact miss w hw e

#print axioms infinite_of_profile
end Burnside5.Burnside.RootLabels
