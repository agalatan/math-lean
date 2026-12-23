import Audit4.Orbit

/-! The literal signed bracket and its discrete second difference. -/
namespace Wheel125.Cubic
open BurnsideFrontier

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

/-- Right-conjugation convention, so [x,y] = x⁻¹ x^y. -/
def bracket {G : Type*} [Group G] (x y : G) : G := x⁻¹ * y⁻¹ * x * y

theorem flipEval (l : W) : eval b25A b25B (flip l) = (eval b25A b25B l)⁻¹ := by
  induction l with
  | nil => simp [flip]
  | cons c l ih =>
    unfold flip at *
    rw [List.reverse_cons,List.flatMap_append,eval_append,ih,eval_cons,mul_inv_rev]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,eval_cons,eval_nil,mul_one,four]

theorem rho_eq :
    eval b25A b25B rho =
    bracket (bracket (eval b25A b25B v) (eval b25A b25B u)) (eval b25A b25B u) := by
  have a : eval b25A b25B iu = (eval b25A b25B u)⁻¹ := by
    simp only [iu,u,eval_append,flipEval,mul_inv_rev,inv_inv]
  have b : eval b25A b25B iv = (eval b25A b25B v)⁻¹ := by
    simp only [iv,v,eval_append,flipEval,mul_inv_rev,inv_inv]
  simp only [rho,eval_append,a,b,bracket,mul_inv_rev,inv_inv,mul_assoc]

private theorem armMem (i : Fin 5) :
    (eval b25A b25B u ^ i.val)⁻¹ * eval b25A b25B v * eval b25A b25B u ^ i.val
      ∈ J b25A b25B := by
  refine Subgroup.subset_closure ⟨-i,v,Or.inl rfl,?_⟩
  have t : ∀ j : Fin 5, (-j).val + j.val = 0 ∨ (-j).val + j.val = 5 := by decide +kernel
  have e : eval b25A b25B u ^ (-i).val = (eval b25A b25B u ^ i.val)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add]
    rcases t i with h|h
    · rw [h,pow_zero]
    rw [h,burnside25_exponent_five]
  rw [e,inv_inv]

/-- The j-th right conjugate v^(u^j) as an element of J. -/
def arm (i : Fin 5) : J b25A b25B := ⟨_,armMem i⟩

private theorem expand (x y : Burnside25) :
    bracket (bracket x y) y = (y⁻¹ * x * y)⁻¹ * x * (y⁻¹ * x * y)⁻¹ *
      ((y^2)⁻¹ * x * y^2) := by
  simp only [bracket,pow_two,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]

theorem rho_arms :
    eval b25A b25B rho =
      ((arm 1)⁻¹ * arm 0 * (arm 1)⁻¹ * arm 2 : J b25A b25B).val := by
  rw [rho_eq,expand]
  change _ = ( (eval b25A b25B u ^ 1)⁻¹ * eval b25A b25B v * eval b25A b25B u ^ 1)⁻¹ *
    ((eval b25A b25B u ^ 0)⁻¹ * eval b25A b25B v * eval b25A b25B u ^ 0) *
    ((eval b25A b25B u ^ 1)⁻¹ * eval b25A b25B v * eval b25A b25B u ^ 1)⁻¹ *
    ((eval b25A b25B u ^ 2)⁻¹ * eval b25A b25B v * eval b25A b25B u ^ 2)
  rw [pow_one,pow_zero,inv_one,one_mul,mul_one]

theorem rho_mem : eval b25A b25B rho ∈ J b25A b25B := by
  rw [rho_arms]
  exact Subtype.property _

theorem readRho (χ : J b25A b25B →* C) :
    (χ ⟨eval b25A b25B rho,rho_mem⟩).toAdd =
    (χ (arm 0)).toAdd - 2 * (χ (arm 1)).toAdd + (χ (arm 2)).toAdd := by
  have e : (⟨eval b25A b25B rho,rho_mem⟩ : J b25A b25B) =
      (arm 1)⁻¹ * arm 0 * (arm 1)⁻¹ * arm 2 := Subtype.ext rho_arms
  rw [e]
  simp only [map_mul,map_inv,toAdd_mul,toAdd_inv]
  ring

theorem seesRho (χ : J b25A b25B →* C)
    (h : ∀ i : Fin 5, (χ (arm i)).toAdd = (i.val.choose 2 : ZMod 5)) :
    χ ⟨eval b25A b25B rho,rho_mem⟩ ≠ 1 := by
  intro hc
  have e := readRho χ
  rw [hc,h,h,h] at e
  exact (by decide +kernel : (1 : C).toAdd ≠ ((0 : Fin 5).val.choose 2 : ZMod 5) -
    2 * ((1 : Fin 5).val.choose 2 : ZMod 5) + ((2 : Fin 5).val.choose 2 : ZMod 5)) e

#print axioms rho_eq
#print axioms readRho
#print axioms seesRho
end Wheel125.Cubic
