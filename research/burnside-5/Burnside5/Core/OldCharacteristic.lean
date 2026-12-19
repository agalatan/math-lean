-- Burnside5/Core/OldCharacteristic.lean
import Burnside5.Core.OldDiagonal

namespace Burnside5

namespace Burnside.Old
open Subgroup Residual Free

def rels₂ : Set B := {L (x^2) y * (L x y)⁻¹,
  L x (y^2) * (M x y 1)⁻¹ * M x y 2 * (L x y)⁻¹}

def rels₃ : Set B := {A (x^2) y * (A x y)⁻¹, U (x^2) y * (U x y)⁻¹,
  cj (U x (y^2)) (ell x y) * ((U x y)^2)⁻¹}

def orbitSet (s : Set B) : Set B :=
  {z | ∃ α : B ≃* B, ∃ t ∈ s, α t = z}

instance char_orbits (s : Set B) : (closure (orbitSet s)).Characteristic := by
  apply characteristic_iff_le_comap.mpr
  intro f
  apply (closure_le _).mpr
  rintro _ ⟨α,t,ht,rfl⟩
  exact subset_closure (k := orbitSet s) ⟨α.trans f,t,ht,rfl⟩

private theorem kill₂ {G : Type} [Group G] (f : B →* G) :
    rels₂ ⊆ f.ker ↔ Two (f x) (f y) := by
  simp only [rels₂,Set.pair_subset_iff,SetLike.mem_coe,MonoidHom.mem_ker,Two,M,Q,cm,cj,
    map_mul,map_inv,map_pow,map_L,mul_inv_eq_one]

private theorem kill₃ {G : Type} [Group G] (f : B →* G) :
    rels₃ ⊆ f.ker ↔ Three (f x) (f y) := by
  simp only [rels₃,Set.insert_subset_iff,Set.singleton_subset_iff,SetLike.mem_coe,MonoidHom.mem_ker,Three,
    U,D,A,W,p,q,r,t,ell,Words.T,Words.D,Words.c,cj,cm,map_mul,map_inv,map_pow,mul_inv_eq_one]

theorem finite_orbit_quotient (s : Set B) (e : s = rels₂ ∨ s = rels₃) :
    Finite (B ⧸ closure (orbitSet s)) := by
  let f := QuotientGroup.mk' (closure (orbitSet s))
  have sur : Function.Surjective f := QuotientGroup.mk'_surjective _
  have law (α : B ≃* B) : s ⊆ (f.comp α.toMonoidHom).ker := by
    intro z hz
    exact (QuotientGroup.eq_one_iff _).mpr (subset_closure ⟨α,z,hz,rfl⟩)
  apply finite_of_basis (five_of_surjective five f sur) (generated_of_surjective generated f sur)
  rcases e with e|e
  · left
    intro a b p
    obtain ⟨i,j,q,rfl,rfl⟩ := basis_preimage f sur p
    obtain ⟨α,rfl,rfl⟩ := SingleShear.basis_aut q
    exact (kill₂ (f.comp α.toMonoidHom)).mp (e ▸ law α)
  · right
    intro a b p
    obtain ⟨i,j,q,rfl,rfl⟩ := basis_preimage f sur p
    obtain ⟨α,rfl,rfl⟩ := SingleShear.basis_aut q
    exact (kill₃ (f.comp α.toMonoidHom)).mp (e ▸ law α)

theorem characteristic_generation (s : Set B) (e : s = rels₂ ∨ s = rels₃) :
    closure (orbitSet s) = K B := by
  have := finite_orbit_quotient s e
  have : (closure (orbitSet s)).FiniteIndex := finiteIndex_of_finite_quotient
  apply le_antisymm _ (K_le _)
  have := restricted_bound.1
  let f := QuotientGroup.mk' (K B)
  have ok := PC.Short.finite (five_of_surjective five f (QuotientGroup.mk'_surjective _)) (f x) (f y)
  have sub : s ⊆ f.ker := by
    rcases e with rfl|rfl
    · exact (kill₂ f).mpr ok.2
    · exact (kill₃ f).mpr ok.1
  apply (closure_le _).mpr
  rintro _ ⟨α,z,hz,rfl⟩
  have he : z ∈ K B := (QuotientGroup.eq_one_iff _).mp (sub hz)
  exact K_le_comap α.toMonoidHom he

end Burnside.Old

end Burnside5
