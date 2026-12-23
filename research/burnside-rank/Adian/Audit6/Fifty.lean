import Audit6.Spectrum
namespace Wheel125.Fifty
open BurnsideFrontier

variable {G : Type*} [Group G]

def diff (x t : G) : G := x * (t⁻¹ * x * t)⁻¹

/-- Take the difference of adjacent conjugates in place of the second mark. -/
theorem descent (e : IsExponentFive G) (x t : G)
    (h : Finite (Subgroup.closure ({diff x t,x} : Set G))) :
    Finite (Subgroup.closure ({x,t} : Set G)) := by
  apply (exponent_five_adjacent_finite_iff e x t).mp
  let L := Subgroup.closure ({diff x t,x} : Set G)
  have a : x ∈ L := Subgroup.subset_closure (by simp)
  have b : diff x t ∈ L := Subgroup.subset_closure (by simp)
  have c : t⁻¹ * x * t ∈ L := by
    have d := L.mul_mem (L.inv_mem b) a
    rwa [show (diff x t)⁻¹ * x = t⁻¹ * x * t by unfold diff; group] at d
  have le : Subgroup.closure ({x,t⁻¹*x*t} : Set G) ≤ L := by
    rw [Subgroup.closure_le]
    simp only [Set.insert_subset_iff,Set.singleton_subset_iff,SetLike.mem_coe]
    exact ⟨a,c⟩
  exact Finite.of_injective _ (Subgroup.inclusion_injective le)

def term (x t : G) : G :=
  let p := diff x t
  let q := x⁻¹ * p * x
  diff p q⁻¹

theorem finitePair (e : IsExponentFive G) (x t : G)
    (h : Commute (term x t) ((diff x t)⁻¹ * term x t * diff x t)) :
    Finite (Subgroup.closure ({x,t} : Set G)) := by
  let p := diff x t
  let q := x⁻¹ * p * x
  have hp := descent e p q⁻¹ (exponent_five_commute_adjacent_finite e h)
  apply descent e x t
  apply (exponent_five_adjacent_finite_iff e p x).mp
  let L := Subgroup.closure ({p,q⁻¹} : Set G)
  have a : p ∈ L := Subgroup.subset_closure (by simp)
  have b : q⁻¹ ∈ L := Subgroup.subset_closure (by simp)
  have c : q ∈ L := by simpa using L.inv_mem b
  have le : Subgroup.closure ({p,q} : Set G) ≤ L := by
    rw [Subgroup.closure_le]
    simp only [Set.insert_subset_iff,Set.singleton_subset_iff,SetLike.mem_coe]
    exact ⟨a,c⟩
  exact Finite.of_injective _ (Subgroup.inclusion_injective le)

def test (a b : G) : G :=
  let f := term a b
  let p := diff a b
  f⁻¹ * (p⁻¹ * f * p)⁻¹ * f * (p⁻¹ * f * p)

theorem criterion (e : IsExponentFive G) (x t : G) (h : test x t = 1) :
    Finite (Subgroup.closure ({x,t} : Set G)) := by
  apply finitePair e x t
  let f := term x t
  let r := (diff x t)⁻¹ * f * diff x t
  change f * r = r * f
  calc
    _ = r * f * test x t := by
      change f * r = r * f * (f⁻¹ * r⁻¹ * f * r)
      group
    _ = _ := by rw [h,mul_one]

theorem ordinary (h : test b25A b25B = 1) : Finite Burnside25 := by
  have d := criterion burnside25_exponent_five b25A b25B h
  rw [burnside25_closure_ab] at d
  exact Finite.of_injective (fun x : Burnside25 => (⟨x,Subgroup.mem_top x⟩ : (⊤ : Subgroup Burnside25)))
    (fun _ _ hxy => congrArg Subtype.val hxy)

#print axioms descent
#print axioms finitePair
#print axioms criterion
#print axioms ordinary
end Wheel125.Fifty
