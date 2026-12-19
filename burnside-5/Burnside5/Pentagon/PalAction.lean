-- Burnside5/Pentagon/PalAction.lean
import Burnside5.Pentagon.ZLiteral

/-! The conjugation action in the primitive marking (x, marked). -/
namespace Pentagon.Primitive
open Realization Commuting Commuting.Letters
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace PalProof
open Literal
private abbrev l := Letter.a
private abbrev L := Letter.Aa
private abbrev r := Letter.b
private abbrev R := Letter.B

def H9 := [L,r,L,r,r,L,r,L,L]
def roots : List Word := [
  [l,r,L,r,L,r,l,r,L,r,l,R,l,R,L,R,l,R,l,R,L],
  [l,r,L,r,L,r,l,r,L,L,R,l,R,l,R,L],
  [l,r,L,r,L,r,l,l,R,l,R,L,L,R,l,R,L,R,l,l,r,L,r,l,l,r,L,r,L,L,R,l,R,l,R,L],
  [l,r,L,r,L,r,l,l,R,l,R,L,L,L,L,R,l,R,l,R,L],
  [l,r,L,r,L,r,l,R,l,R,l,R,L],
  [l,r,L,L],
  [l],
  [L,r,L,r,l,R,l,R,l],
  [L,R,l,R,l]]

def first := substWord [l,r] [r] (invert G19 ++ [l] ++ G19)
def second := H9 ++ [l,l,l] ++ H9 ++ [l,l,l] ++ H9 ++ H9

theorem certificate : run (first ++ invert second) [] = reduce roots [] := by decide +kernel

theorem certificate_value : value first = value second := by
  have E : ∀ us : List Word, product x y us = 1 := by
    intro us
    induction us with
    | nil => rfl
    | cons h t ih =>
      change (value h)^5 * product x y t = 1
      rw [Realization.five,ih,mul_one]
  have w := congrArg (eval x y) certificate
  rw [eval_run,eval_reduce,eval_nil,E,mul_one,mul_one] at w
  change value (first ++ invert second) = 1 at w
  rwa [val_append,val_invert,mul_inv_eq_one] at w

theorem a3 : x^3 = x⁻¹ * x⁻¹ := by rw [triple,pow_succ,pow_two]

theorem H9_eq : value H9 = marked := by
  have E : P (p x y) = p x (p x y) := by
    simp only [p,map_mul,map_inv,P_x,P_y]
  rw [marked,pow_two,MulAut.mul_apply,P_y,E,p,p,MulAut.conj_apply]
  calc _ = x⁻¹ * y * x⁻¹ * y * y * x⁻¹ * y * x^3 := by
            rw [a3]
            simp only [H9,value,eval_cons,eval_nil,val,r,L,mul_one,mul_assoc]
       _ = _ := by simp only [pow_succ,pow_zero,one_mul]; group

theorem first_eq : value first = beta⁻¹ ((coeff x y)⁻¹ * x * coeff x y) := by
  have a : beta⁻¹ x = value [l,r] := by
    change subst (x*y) y x = _
    simp [value,eval,l,r,val,Realization.subst]
  have b : beta⁻¹ y = value [r] := by
    change subst (x*y) y y = _
    simp [value,eval,r,val,Realization.subst]
  rw [first,val_subst _ a b,val_append,val_append,val_invert,coeff_value,val_a]

theorem second_eq : value second = marked * x^3 * marked * x^3 * marked^2 := by
  have e : value [l,l,l] = x^3 := by
    simp [value,eval,l,val,pow_succ,mul_assoc]
  simp only [second,val_append,H9_eq,e,pow_two,mul_assoc]

theorem incl_inv_beta (w : B) : MulAut.conj s⁻¹ (incl w) = incl (beta⁻¹ w) := by
  apply (MulAut.conj s).injective
  rw [incl_beta,show beta (beta⁻¹ w) = w by rw [← MulAut.mul_apply,mul_inv_cancel,MulAut.one_apply],
    MulAut.conj_apply,MulAut.conj_apply]
  group
end PalProof

def c : S := g a s * (k a s)^2

theorem c_five : c^5 = incl W := by rw [c,mixed cover,norm_eq]

theorem g_action : (g a s)⁻¹ * incl x * g a s =
    incl (marked * x^3 * marked * x^3 * marked^2) := by
  rw [g_form',←PalProof.second_eq,←PalProof.certificate_value,PalProof.first_eq,
      ←PalProof.incl_inv_beta,MulAut.conj_apply,map_mul incl,map_mul incl,map_inv incl]
  group

theorem action_h : c⁻¹ * incl marked * c = incl marked := by
  have e : Commute c (k a s) := signed_pair.mul_left ((Commute.refl _).pow_left 2)
  rw [marked_eq,e.inv_left.eq,inv_mul_cancel_right]

theorem action_x : c⁻¹ * incl x * c =
    incl (marked⁻¹ * (x^2)⁻¹ * marked * (x^2)⁻¹ * marked⁻¹) := by
  have t : marked^2 * marked^2 = marked⁻¹ := by
    rw [←pow_add,show (2:ℕ)+2=4 by rfl,fourth (Realization.five marked)]
  calc _ = (incl marked ^ 2)⁻¹ * ((g a s)⁻¹ * incl x * g a s) * incl marked ^ 2 := by
            rw [marked_eq,c]; group
       _ = incl ((marked ^ 2)⁻¹ * (marked * x^3 * marked * x^3 * marked^2) * marked ^ 2) := by
            rw [g_action]; simp only [map_mul incl,map_inv incl,map_pow incl]
       _ = _ := by
            congr 1
            rw [mul_assoc, mul_assoc _ (marked^2),t,PalProof.a3]
            simp only [pow_two]; group

#print axioms g_action
#print axioms action_h
#print axioms action_x
end Pentagon.Primitive
