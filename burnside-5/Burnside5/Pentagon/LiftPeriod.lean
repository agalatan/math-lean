-- Burnside5/Pentagon/LiftPeriod.lean
import Burnside5.Pentagon.Bridge
import Burnside5.Pentagon.Coefficient
namespace Pentagon.Period
open Realization Primitive Commuting
variable {G : Type*} [Group G]

theorem coeff_norm :
    stepCoeff * act^[1] stepCoeff * act^[2] stepCoeff * act^[3] stepCoeff *
    act^[4] stepCoeff = z := by
  apply em_inj
  simp only [map_mul emb,em_iter,em_z,pow_one]
  exact stepNorm

def liftF (h : Five G) (p : (G × G) × G) : (G × G) × G :=
  (F p.1,p.2 * ev h p.1 stepCoeff)

theorem liftF5 (h : Five G) (p : G × G) (v : G) :
    (liftF h)^[5] (p,v) = (byConj (ev h p z)⁻¹ p,v * ev h p z) := by
  apply Prod.ext
  · exact F5 h p
  · change v * ev h p stepCoeff * ev h (F^[1] p) stepCoeff *
        ev h (F^[2] p) stepCoeff * ev h (F^[3] p) stepCoeff * ev h (F^[4] p) stepCoeff =
        v * ev h p z
    rw [ev_iter,ev_iter,ev_iter,ev_iter,←coeff_norm,map_mul,map_mul,map_mul,map_mul]
    simp only [mul_assoc]

theorem eval_byConj (h : Five G) (p : G × G) (t : G) (u : B) :
    ev h (byConj t p) u = t * ev h p u * t⁻¹ := by
  have E : ev h (byConj t p) = (MulAut.conj t).toMonoidHom.comp (ev h p) := by
    apply hom_ext <;> simp only [ev_x,ev_y,byConj,MonoidHom.comp_apply,
      toMH,MulAut.conj_apply]
  rw [E,MonoidHom.comp_apply,toMH,MulAut.conj_apply]
theorem lift_iter (h : Five G) (p : G × G) (v : G) (n : ℕ) :
    (liftF h)^[5*n] (p,v) =
      (byConj ((ev h p z)^n)⁻¹ p,v * (ev h p z)^n) := by
  induction n with
  | zero => simp [byConj_one]
  | succ n ih =>
    let u := ev h p z
    have H : ev h (byConj (u^n)⁻¹ p) z = u := by
      rw [eval_byConj,inv_inv]
      change (u^n)⁻¹ * u * u^n = u
      rw [mul_assoc,←pow_succ',pow_succ,inv_mul_cancel_left]
    rw [Nat.mul_succ,Nat.add_comm,Function.iterate_add_apply,ih,liftF5,H,byConj_mul,
      pow_succ (ev h p z) n,mul_inv_rev,mul_assoc]
    
theorem liftF25 (h : Five G) (p : (G × G) × G) : (liftF h)^[25] p = p := by
  rcases p with ⟨p,v⟩
  rw [show (25:ℕ)=5*5 by rfl,lift_iter,h,inv_one,byConj_one,mul_one]

theorem exact_at (h : Five G) (p : G × G) (v : G) :
    (liftF h)^[5] (p,v) = (p,v) ↔ ev h p z = 1 := by
  rw [liftF5]
  constructor
  · intro e
    have q : v * ev h p z = v := congrArg Prod.snd e
    exact mul_left_cancel (q.trans (mul_one v).symm)
  · intro e
    rw [e,inv_one,byConj_one,mul_one]

theorem exact_fifth :
    (liftF five)^[5] ((x,y),1) = ((x,y),1) ↔ g a s ^ 5 = 1 := by
  have E : ev five (x,y) = MonoidHom.id B := by apply hom_ext <;> simp
  rw [exact_at,E,MonoidHom.id_apply,target]

theorem all_lifts :
    (∀ p : (B × B) × B, (liftF five)^[5] p = p) ↔ g a s ^ 5 = 1 := by
  refine ⟨fun e => exact_fifth.mp (e _),?_⟩
  rintro h ⟨p,v⟩
  rw [exact_at,target.mpr h,map_one]

#print axioms liftF25
#print axioms all_lifts
end Pentagon.Period
