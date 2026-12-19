-- Burnside5/Pentagon/ZLiteral.lean
import Burnside5.Pentagon.Primitive

/-! Literal witnesses in the alphabet a,b,A,B. Only adjacent inverse pairs
and the fifth powers of the individual generators are reduced in the
finite computations below. -/
namespace Pentagon.Primitive
open Realization Commuting Commuting.Letters
namespace Literal
open Commuting.Letters.Letter hiding B a b
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def value := eval x y
def invert (w : Word) : Word := w.reverse.map inverse
def substWord (u v : Word) (w : Word) : Word :=
  w.flatMap (fun l => match l with
    | .a => u | .Aa => invert u | .b => v | .B => invert v)

theorem val_append (u v : Word) : value (u ++ v) = value u * value v := by
  simp [value,eval]

theorem val_invert (w : Word) : value (invert w) = (value w)⁻¹ := by
  induction w with
  | nil => simp [value,eval,invert]
  | cons l w ih =>
    have t : invert (l::w) = invert w ++ [inverse l] := by simp [invert]
    rw [t,val_append,ih]
    simp only [value,eval_cons,eval_nil,mul_one,mul_inv_rev]
    cases l <;> simp [inverse,val]

theorem val_subst (f : MulAut B) {u v : Word} (hu : f x = value u) (hv : f y = value v)
    (w : Word) : value (substWord u v w) = f (value w) := by
  induction w with
  | nil => simp [substWord,value,eval_nil]
  | cons l w ih =>
    rw [substWord,List.flatMap_cons,val_append]
    unfold substWord at ih
    rw [ih]
    conv => rhs; rw [value,eval_cons,map_mul]
    cases l <;> simp only [val,val_invert,map_inv,hu,hv] <;> rfl

def push5 (l : Letter) (w : Word) : Word :=
  match w with
  | t::r::u => if l=t ∧ t=r then inverse l :: inverse l :: u else push l w
  | _ => push l w

def run5 (w : Word) := w.foldr push5 []

theorem triple (g : B) : g⁻¹*g⁻¹ = g*g*g := by
  apply mul_left_cancel (a := g*g)
  rw [show g*g*(g⁻¹*g⁻¹)=1 by group]
  rw [←five g]
  simp only [pow_succ,pow_zero,one_mul,mul_assoc]

theorem val_push5 (l : Letter) (w : Word) :
    value (push5 l w) = val x y l * value w := by
  match w with
  | [] => exact eval_push x y l []
  | [t] => exact eval_push x y l [t]
  | t::r::w =>
    rw [push5]
    split
    · rename_i h
      rcases h with ⟨rfl,rfl⟩
      have e : val x y (inverse l) = (val x y l)⁻¹ := by cases l <;> simp [val,inverse]
      simp only [value,eval_cons,e]
      rw [←mul_assoc,triple]
      simp only [mul_assoc]
    · exact eval_push x y l (t::r::w)

theorem val_run5 (w : Word) : value (run5 w) = value w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    change value (push5 l (run5 w)) = _
    rw [val_push5,ih]
    exact (eval_cons _ _ _ _).symm

def G19 := [Letter.a,Letter.a,Letter.b,Aa,Letter.b,Aa,Letter.b,Aa,Letter.B,Letter.a,Letter.B,Aa,Letter.B,Letter.a,Letter.B,Letter.B,Letter.a,Letter.B,Aa]
def W84 := [Letter.a,Letter.a,Letter.b,Aa,Letter.b,Aa,Letter.b,Aa,Letter.B,Letter.a,Letter.B,Aa,Letter.B,Letter.a,Letter.B,Letter.B,Letter.a,Letter.B,Letter.B,Letter.a,Letter.b,Aa,Letter.b,Letter.b,Aa,Letter.b,Letter.b,Aa,Letter.B,Letter.a,Letter.B,Aa,Letter.B,Letter.a,Letter.b,Letter.b,Letter.a,Letter.b,Letter.b,Letter.a,Letter.b,Aa,Letter.B,Letter.B,Aa,Letter.B,Letter.B,Aa,Letter.B,Letter.a,Letter.B,Aa,Letter.B,Letter.a,Letter.b,Letter.a,Letter.b,Letter.a,Letter.b,Aa,Letter.B,Aa,Letter.B,Aa,Letter.B,Letter.a,Letter.B,Aa,Letter.B,Aa,Aa,Letter.b,Letter.a,Letter.a,Letter.B,Letter.a,Letter.B,Aa,Letter.B,Letter.a,Letter.B,Letter.a,Letter.B,Aa]
def Z436 := [Aa,Letter.b,Aa,Aa,Letter.b,Aa,Letter.b,Aa,Aa,Letter.b,Aa,Letter.b,Aa,Aa,Letter.b,Aa,Letter.b,Aa,Aa,Letter.b,Aa,Letter.b,Aa,Aa,Letter.b,Aa,Letter.b,Aa,Aa,Letter.b,Aa,Letter.B,Letter.a,Letter.a,Letter.B,Letter.a,Letter.B,Letter.a,Letter.a,Letter.B,Letter.a,Letter.B,Letter.a,Letter.a,Letter.B,Letter.a,Letter.B,Letter.a,Letter.a,Letter.B,Aa,Letter.B,Letter.a,Letter.a,Letter.B,Letter.a,Letter.B,Letter.a,Letter.a,Letter.B,Letter.a,Letter.B,Letter.a,Letter.a,Letter.B,Letter.a,Letter.B,Letter.a,Letter.a,Letter.B,Letter.B,Letter.a,Letter.a,Letter.B,Letter.a,Letter.B,Letter.a,Letter.a,Letter.B,Letter.a,Letter.B,Letter.a,Letter.a,Letter.B,Letter.a,Letter.B,Letter.a,Letter.a,Letter.B,Letter.B,Letter.a,Letter.a,Letter.B,Letter.a,Letter.B,Letter.a,Letter.a,Letter.B,Letter.a,Letter.b,Aa,Aa,Letter.b,Aa,Letter.b,Aa,Aa,Letter.b,Aa,Letter.b,Aa,Aa,Letter.b,Aa,Letter.b,Aa,Aa,Letter.b,Letter.b,Aa,Aa,Letter.b,Aa,Letter.b,Aa,Aa,Letter.b,Aa,Letter.b,Aa,Aa,Letter.b,Aa,Letter.b,Aa,Aa,Letter.b,Letter.b,Aa,Aa,Letter.b,Aa,Letter.b,Aa,Aa,Letter.b,Aa,Letter.B,Letter.a,Letter.a,Letter.B,Letter.a,Letter.B,Letter.a,Letter.a,Letter.B,Letter.a,Letter.B,Letter.a,Letter.a,Letter.B,Letter.a,Letter.B,Letter.a,Letter.a,Letter.B,Aa,Letter.B,Letter.a,Letter.a,Letter.B,Letter.a,Letter.B,Letter.a,Letter.a,Letter.B,Letter.a,Letter.b,Aa,Aa,Letter.b,Aa,Letter.b,Aa,Aa,Letter.b,Letter.b,Aa,Aa,Letter.b,Aa,Letter.b,Aa,Aa,Letter.b,Letter.a,Letter.b,Aa,Aa,Letter.b,Aa,Letter.b,Aa,Aa,Letter.b,Letter.b,Aa,Aa,Letter.b,Aa,Letter.b,Aa,Aa,Letter.b,Letter.a,Letter.b,Aa,Aa,Letter.b,Aa,Letter.b,Aa,Aa,Letter.b,Aa,Letter.B,Letter.a,Letter.a,Letter.B,Letter.a,Letter.B,Letter.a,Letter.a,Letter.B,Letter.B,Letter.a,Letter.a,Letter.B,Letter.a,Letter.B,Letter.a,Letter.a,Letter.B,Aa,Letter.B,Letter.a,Letter.a,Letter.B,Letter.a,Letter.B,Letter.a,Letter.a,Letter.B,Letter.B,Letter.a,Letter.a,Letter.B,Letter.a,Letter.B,Letter.a,Letter.a,Letter.B,Aa,Letter.B,Letter.a,Letter.a,Letter.B,Letter.a,Letter.B,Letter.a,Letter.a,Letter.B,Letter.a,Letter.B,Letter.a,Letter.a,Letter.B,Letter.a,Letter.B,Letter.a,Letter.a,Letter.B,Aa,Letter.B,Letter.a,Letter.a,Letter.B,Letter.a,Letter.B,Letter.a,Letter.a,Letter.B,Letter.a,Letter.b,Aa,Aa,Letter.b,Aa,Letter.b,Aa,Aa,Letter.b,Letter.a,Letter.b,Aa,Aa,Letter.b,Aa,Letter.b,Aa,Aa,Letter.b,Letter.a,Letter.b,Aa,Aa,Letter.b,Aa,Letter.b,Aa,Aa,Letter.b,Aa,Letter.B,Letter.a,Letter.a,Letter.B,Letter.a,Letter.B,Letter.a,Letter.a,Letter.B,Aa,Letter.B,Letter.a,Letter.a,Letter.B,Letter.a,Letter.B,Letter.a,Letter.a,Letter.B,Aa,Letter.B,Letter.a,Letter.a,Letter.B,Letter.a,Letter.B,Letter.a,Letter.a,Letter.B,Letter.a,Letter.B,Letter.a,Letter.a,Letter.B,Letter.a,Letter.B,Letter.a,Letter.a,Letter.B,Aa,Letter.B,Letter.a,Letter.a,Letter.B,Letter.a,Letter.B,Letter.a,Letter.a,Letter.B,Aa,Aa,Letter.b,Aa,Aa,Letter.b,Aa,Letter.b,Aa,Aa,Letter.b,Letter.a,Letter.a,Letter.B,Letter.a,Letter.a,Letter.B,Letter.a,Letter.B,Letter.a,Letter.a,Letter.B,Letter.a,Letter.B,Letter.a,Letter.a,Letter.B,Letter.a,Letter.B,Letter.a,Letter.a,Letter.B,Aa,Letter.B,Letter.a,Letter.a,Letter.B,Letter.a,Letter.B,Letter.a,Letter.a,Letter.B,Letter.a,Letter.B,Letter.a,Letter.a,Letter.B,Letter.a,Letter.B,Letter.a,Letter.a,Letter.B,Letter.a,Letter.B,Letter.a,Letter.a,Letter.B,Letter.a,Letter.B,Letter.a,Letter.a,Letter.B,Letter.a,Letter.a]
def act := substWord ([Letter.a,Letter.B]) ([Letter.b])
def inv2 := [Letter.a,Letter.b,Aa,Aa,Letter.b,Aa,Letter.b,Aa,Aa,Letter.b,Aa]

theorem lengths : G19.length = 19 ∧ W84.length = 84 ∧ Z436.length = 436 := by decide +kernel

theorem coeff_value : coeff x y = value G19 := by
  change _ = value [Letter.a,Letter.a,Letter.b,Aa,Letter.b,Aa,Letter.b,Aa,Letter.B,Letter.a,Letter.B,Aa,Letter.B,Letter.a,Letter.B,Letter.B,Letter.a,Letter.B,Aa]
  simp only [value,eval_cons,eval_nil,val,coeff,mul_one,mul_assoc]

theorem act_value (w : Word) : value (act w) = beta (value w) := by
  apply val_subst beta
  · change beta x = eval x y [Letter.a,Letter.B]
    simp [eval,val]
  · change beta y = eval x y [Letter.b]
    simp [eval,val]

theorem check_W : run5 (G19 ++ act G19 ++ act (act G19) ++ act (act (act G19))
    ++ act (act (act (act G19)))) = W84 := by decide +kernel

theorem W_eq : value W84 = W := by
  rw [←check_W,val_run5]
  simp only [val_append,act_value,W,norm,coeff_value]


def inv1 := [Letter.a,Letter.a,Letter.B,Letter.a,Letter.a,Letter.B,Letter.a]

theorem val_a : value [Letter.a] = x := by simp [value,eval,val]
theorem val_A : value [Aa] = x⁻¹ := by simp [value,eval,val]
theorem inv1_value : P⁻¹ y = value inv1 := by
  rw [Pi_y,q,show (y * (x^2)⁻¹)^3 = ((y * (x^2)⁻¹)⁻¹)^2 by
     rw [pow_two ((y * (x^2)⁻¹)⁻¹),triple,pow_succ,pow_two]]
  simp only [pow_two,mul_inv_rev,inv_inv,inv1,value,
    eval_cons,eval_nil,val,mul_assoc,mul_one]

theorem check_inv2 : run5 (substWord [Letter.a] inv1 inv1) = inv2 := by decide +kernel
theorem inv2_value : ((P⁻¹)^2) y = value inv2 := by
  rw [←check_inv2,val_run5,val_subst P⁻¹ (Pi_x.trans val_a.symm) inv1_value,
    pow_two,MulAut.mul_apply,inv1_value]

theorem check_z : run5 (substWord [Letter.a] inv2 ([Letter.a] ++ W84 ++ [Aa])) = Z436 := by
  decide +kernel

theorem z_eq : value Z436 = z := by
  have t : ((P⁻¹)^2) x = value [Letter.a] := by
    rw [pow_two,MulAut.mul_apply,Pi_x,Pi_x,val_a]
  rw [←check_z,val_run5,val_subst _ t inv2_value,val_append,val_append,val_A,val_a,W_eq,
    z,transport,MulAut.mul_apply,MulAut.conj_apply]

theorem literal_commutation : Commute (value Z436) y := by rw [z_eq]; exact centralizes
theorem literal_target : value Z436 = 1 ↔ g Realization.a s ^ 5 = 1 := by rw [z_eq,target]

def character : B →* C := lift (by
  intro z
  obtain ⟨n,rfl⟩ := cyclic z
  rw [pow_right_comm,t_five,one_pow]) 1 t

theorem character_y : character y = t := by unfold character; apply lift_y
theorem character_x : character x = 1 := by unfold character; apply lift_x

theorem char_value (w : Word) : character (value w) = eval 1 t w := by
  induction w with
  | nil => exact map_one character
  | cons l w ih =>
    unfold value at *
    rw [eval_cons,eval_cons,map_mul,ih]
    cases l <;> simp only [val,character_x,character_y,map_inv]

theorem z0 : character z = 1 := by
  rw [←z_eq,char_value]
  decide +kernel

#print axioms literal_commutation
#print axioms literal_target
#print axioms z0
end Literal
end Pentagon.Primitive
