-- burnside-5/Burnside5/Transport/Substitution.lean
import Burnside5.Transport.Adjusted
import Mathlib.GroupTheory.Commutator.Basic

/-! A substitution that is the identity modulo a subgroup N lifts a correction
modulo the commutator of M to a correction modulo the third derived subgroup
of the ambient group. No finiteness or exponent hypotheses are needed. -/
namespace Burnside.Substitution

variable {F : Type*} [Group F] {M N : Subgroup F}

def second (F : Type*) [Group F] : Subgroup F := ⁅commutator F, commutator F⁆
def third (F : Type*) [Group F] : Subgroup F := ⁅second F, second F⁆

def defect (ρ : M →* F) (b : M) : F := (b : F) * (ρ b)⁻¹

def correction (ρ : M →* F) (T C : M) : F := defect ρ T * ρ C

theorem correction_error (ρ : M →* F) (T C : M) :
    (correction ρ T C)⁻¹ * (T : F) = ρ (C⁻¹ * T) := by
  rw [correction, defect, map_mul, map_inv]
  group

theorem correction_mem (ρ : M →* F) (T C : M)
    (agrees : ∀ b : M, (b : F) * (ρ b)⁻¹ ∈ N) (hc : (C : F) ∈ N) :
    correction ρ T C ∈ N := by
  have h := N.mul_mem (N.inv_mem (agrees C)) hc
  rw [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one] at h
  exact N.mul_mem (agrees T) h

/-- The range condition can refer to an arbitrary subgroup of the ambient group. -/
theorem correction_mod (ρ : M →* F) (T C : M) {D : Subgroup F}
    (hr : ρ.range ≤ D) (he : C⁻¹ * T ∈ commutator M) :
    (correction ρ T C)⁻¹ * (T : F) ∈ ⁅D,D⁆ := by
  rw [correction_error]
  have h := Subgroup.mem_map_of_mem ρ he
  rw [map_commutator_eq] at h
  exact Subgroup.commutator_mono hr hr h

/-- In particular the new error lies in the third derived subgroup F'''.
Normality of N is only needed in applications to interpretation modulo N. -/
theorem substitution (ρ : M →* F) (T C : M)
    (hr : ρ.range ≤ second F)
    (agrees : ∀ b : M, (b : F) * (ρ b)⁻¹ ∈ N)
    (hc : (C : F) ∈ N) (he : C⁻¹ * T ∈ commutator M) :
    correction ρ T C ∈ N ∧
    (correction ρ T C)⁻¹ * (T : F) ∈ third F :=
  ⟨correction_mem ρ T C agrees hc, correction_mod ρ T C hr he⟩

/-- Equivalent version for a commutator-subgroup hypothesis in the ambient group. -/
theorem substitution_ambient (ρ : M →* F) (T C : M)
    (hr : ∀ b, ρ b ∈ second F)
    (agrees : ∀ b : M, (b : F) * (ρ b)⁻¹ ∈ N)
    (hc : (C : F) ∈ N) (he : (C : F)⁻¹ * (T : F) ∈ ⁅M,M⁆) :
    correction ρ T C ∈ N ∧
    (correction ρ T C)⁻¹ * (T : F) ∈ third F := by
  refine substitution ρ T C ?_ agrees hc ?_
  · rintro _ ⟨b,rfl⟩
    exact hr b
  · rw [← M.map_subtype_commutator] at he
    obtain ⟨z,hz,eq⟩ := he
    have eq' : z = C⁻¹ * T := Subtype.ext eq
    rwa [← eq']

/-- The entry for each z is p * (z * (ρ z)⁻¹) * p⁻¹ where p is the
initial prefix multiplied by all preceding entries in M, in order. -/
def pieces (ρ : M →* F) (p : F) : List M → List F
  | [] => []
  | z :: zs => (p * defect ρ z * p⁻¹) :: pieces ρ (p * (z : F)) zs

theorem pieces_length (ρ : M →* F) (p : F) (zs : List M) :
    (pieces ρ p zs).length = zs.length := by
  induction zs generalizing p with
  | nil => rfl
  | cons z zs ih => simp [pieces,ih]

theorem pieces_prod (ρ : M →* F) (p : F) (zs : List M) :
    (pieces ρ p zs).reverse.prod = p * defect ρ zs.prod * p⁻¹ := by
  induction zs generalizing p with
  | nil => simp [pieces,defect]
  | cons z zs ih =>
    rw [pieces,List.reverse_cons,List.prod_append,ih,List.prod_singleton,List.prod_cons]
    simp only [defect,Subgroup.coe_mul,map_mul]
    group

theorem split_defect (ρ : M →* F) (zs : List M) :
    (pieces ρ 1 zs).reverse.prod = ((zs.prod : M) : F) * (ρ zs.prod)⁻¹ := by
  simpa [defect] using pieces_prod ρ 1 zs

theorem correction_list (ρ : M →* F) (zs cs : List M) :
    ((pieces ρ 1 zs).reverse ++ cs.map ρ).prod = correction ρ zs.prod cs.prod := by
  rw [List.prod_append,split_defect,← map_list_prod,correction,defect]

/-- For normal N each prefix conjugate is itself in N, as is each
substituted correction block whose original value belongs to N. -/
theorem correction_list_mem [N.Normal] (ρ : M →* F) (zs cs : List M)
    (agrees : ∀ b : M, (b : F) * (ρ b)⁻¹ ∈ N)
    (hc : ∀ c ∈ cs, (c : F) ∈ N) :
    ∀ w ∈ (pieces ρ 1 zs).reverse ++ cs.map ρ, w ∈ N := by
  have hp (p : F) : ∀ w ∈ pieces ρ p zs, w ∈ N := by
    induction zs generalizing p with
    | nil => simp [pieces]
    | cons z zs ih =>
      intro w hw
      rw [pieces,List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact (inferInstance : N.Normal).conj_mem _ (agrees z) p
      · exact ih _ w hw
  intro w hw
  rw [List.mem_append,List.mem_reverse,List.mem_map] at hw
  rcases hw with h | ⟨c,h,rfl⟩
  · exact hp 1 w h
  · have e := N.mul_mem (N.inv_mem (agrees c)) (hc c h)
    rwa [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one] at e

end Burnside.Substitution

#print axioms Burnside.Substitution.substitution
#print axioms Burnside.Substitution.substitution_ambient
#print axioms Burnside.Substitution.split_defect
#print axioms Burnside.Substitution.correction_list

#print axioms Burnside.Substitution.correction_list_mem
