-- Burnside5/Pentagon/Bridge.lean
import Burnside5.Pentagon.Period
import Burnside5.Pentagon.PalAction
namespace Pentagon.Period
open Realization Primitive
variable {G : Type*} [Group G]

theorem toMH {H : Type*} [Group H] (m : MulAut H) (u : H) : m.toMonoidHom u = m u := rfl
def emb : B →* S := incl.comp (transport⁻¹).toMonoidHom
def ev (h : Five G) (p : G × G) : B →* G := lift h p.1 p.2
def act := ev five (F (x,y))

theorem em_x : emb x = incl x := by
  have e : transport x = x := by
    rw [transport,MulAut.mul_apply,MulAut.conj_apply,pow_two,MulAut.mul_apply]
    rw [mul_inv_cancel_right,Pi_x,Pi_x]
  change incl (transport⁻¹ x) = _
  have l : transport⁻¹ x = x := calc
    _ = transport⁻¹ (transport x) := congrArg (⇑(transport⁻¹)) e.symm
    _ = x := by rw [← MulAut.mul_apply,inv_mul_cancel,MulAut.one_apply]
  rw [l]
theorem em_y : emb y = incl marked := by
  change incl (transport⁻¹ y) = _
  rw [←transport_marked,← MulAut.mul_apply,inv_mul_cancel,MulAut.one_apply]

theorem em_z : emb z = incl W := by
  change incl (transport⁻¹ (transport W)) = _
  rw [← MulAut.mul_apply,inv_mul_cancel,MulAut.one_apply]

theorem em_inj : Function.Injective emb := by
  exact (show Function.Injective incl from SemidirectProduct.inl_injective).comp (transport⁻¹).injective

@[simp] theorem ev_x (h : Five G) (p : G × G) : ev h p x = p.1 := lift_x .. 
@[simp] theorem ev_y (h : Five G) (p : G × G) : ev h p y = p.2 := lift_y ..
theorem evF (h : Five G) (p : G × G) : ev h (F p) = (ev h p).comp act := by
  apply hom_ext <;> simp only [MonoidHom.comp_apply,act,ev_x,ev_y,F,map_mul,map_inv,map_pow]
theorem em_act (u : B) : emb (act u) = c⁻¹ * emb u * c := by
  have E : emb.comp act = (MulAut.conj c⁻¹).toMonoidHom.comp emb := by
    apply hom_ext
    · simp only [MonoidHom.comp_apply,act,ev_x,F,map_mul emb,map_inv emb,map_pow emb,em_x,em_y,
        toMH,MulAut.conj_apply,inv_inv,action_x,map_mul incl,map_pow incl,map_inv incl]
    · simp only [MonoidHom.comp_apply,act,ev_y,F,em_y,
        toMH,MulAut.conj_apply,inv_inv,action_h]
  have e := DFunLike.congr_fun E u
  simpa only [MonoidHom.comp_apply,toMH,MulAut.conj_apply,inv_inv] using e

theorem em_iter (u : B) (n : ℕ) : emb (act^[n] u) = (c^n)⁻¹ * emb u * c^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',em_act,ih,pow_succ]
    group

theorem act5 (u : B) : act^[5] u = z⁻¹ * u * z := by
  apply em_inj
  rw [em_iter,map_mul,map_mul,map_inv,em_z,c_five]

theorem ev_iter (h : Five G) (p : G × G) (n : ℕ) (u : B) :
    ev h (F^[n] p) u = ev h p (act^[n] u) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',evF,MonoidHom.comp_apply,ih,Function.iterate_succ_apply]

theorem F5 (h : Five G) (p : G × G) : F^[5] p = byConj (ev h p z)⁻¹ p := by
  apply Prod.ext
  · have t := ev_iter h p 5 x
    rw [ev_x,act5,map_mul,map_mul,map_inv,ev_x] at t
    simpa only [byConj,inv_inv] using t
  · have t := ev_iter h p 5 y
    rw [ev_y,act5,map_mul,map_mul,map_inv,ev_y] at t
    simpa only [byConj,inv_inv] using t

theorem twentieth (h : Five G) (p : G × G) :
    T^[20] p = byConj ((ev h (rev p) z)^2) p := T20 h p _ (F5 h _)

theorem hundredth (h : Five G) (p : G × G) : T^[100] p = p := orbit h p _ (F5 h _)

#print axioms hundredth
#print axioms twentieth
end Pentagon.Period
