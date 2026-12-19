-- burnside-5/Burnside5/Pentagon/ShortLift.lean
import Burnside5.Pentagon.LiftPeriod

/-! A commutator of length eight detects the exceptional power
in the lifted substitution. -/
namespace Pentagon.Period
open Realization Primitive Commuting
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {G : Type*} [Group G]

def short (x y : G) := (x*y⁻¹)^2 * (x⁻¹*y)^2

theorem short_comm (x y : G) :
    short x y = (x*y⁻¹)^2 * x⁻¹ * ((x*y⁻¹)^2)⁻¹ * x := by
  simp only [short,pow_two]
  group

private theorem contract (u v w r t : G) (rt : Commute r t) (tu : Commute t u)
    (uv : Commute u v) (vw : Commute v w) :
    (v*w*r⁻¹*t⁻¹) * (u*v*w⁻¹*r⁻¹)⁻¹ * (t*u*v⁻¹*w⁻¹) *
    (u*v*w⁻¹*r⁻¹) * (r*w*u⁻¹*w*t⁻¹) = v*(w*t⁻¹*w)*v⁻¹ := by
  have E : v⁻¹*w⁻¹*u*v = w⁻¹*u := by
    rw [vw.inv_left.inv_right.eq,mul_assoc,mul_assoc,uv.eq]
    group
  calc _ = v*w*(r⁻¹*t⁻¹*r)*w*v⁻¹*(u⁻¹*t*u)*(v⁻¹*w⁻¹*u*v)*w⁻¹*w*u⁻¹*w*t⁻¹ := by group
       _ = _ := by rw [E,rt.inv_left.inv_right.eq,tu.symm.inv_left.eq]; group

private def h4 := MulAut.conj a (k a s)
private def h3 := MulAut.conj (a^2) (k a s)

private theorem before : h4 = u a s 0 * u a s 1 * (u a s 2)⁻¹ * (u a s 3)⁻¹ := by
  have H : a = (a^(-1:ℤ))⁻¹ := by rw [zpow_neg_one,inv_inv]
  unfold h4 k
  have q (i : ℤ) : MulAut.conj a (u a s i) = u a s (i-1) := by
    have t := Pentagon.shift (a:=a) (s:=s) i (-1)
    rw [←H] at t
    exact t
  simp only [map_mul,map_inv,q]
  rfl

private theorem before2 : h3 = u a s 4 * u a s 0 * (u a s 1)⁻¹ * (u a s 2)⁻¹ := by
  have e : h3 = MulAut.conj a h4 := by
    simp only [h3,h4,MulAut.conj_apply,pow_two,mul_inv_rev,mul_assoc]
  have q (i : ℤ) : MulAut.conj a (u a s i) = u a s (i-1) := by
    have H := Pentagon.shift (a:=a) (s:=s) i (-1)
    rw [zpow_neg_one,inv_inv] at H
    exact H
  rw [e,before]
  simp only [map_mul,map_inv,q]
  rw [show (4:ℤ) = 0-1+5 by rfl,u_period cover]
  rfl

private theorem em_short : emb (short x y) = h4⁻¹ * h3⁻¹ * h4 * k a s := by
  simp only [short,map_mul emb,map_inv emb,em_x,em_y,marked_eq,h4,h3,
    MulAut.conj_apply,pow_two]
  change (a*(k a s)⁻¹*(a*(k a s)⁻¹)) * (a⁻¹*k a s*(a⁻¹*k a s)) = _
  group

theorem short_five : (emb (short x y) * c⁻¹)^5 = 1 := by
  have P : (u a s 2 * (u a s 4)⁻¹ * u a s 2)^5 = 1 := by
    have H := adjacent cover.toShear 2
    have H' := adjacent cover.toShear 3
    apply centralizer_five proj cover.ker (u_torsion cover.toShear 3) _
      ((H.mul_left H'.symm.inv_left).mul_left H)
    rw [proj_u cover]; exact cover.cyclic
  have E : k a s * h4⁻¹ * h3 * h4 * g a s =
      MulAut.conj (u a s 1) (u a s 2 * (u a s 4)⁻¹ * u a s 2) := by
    have H : Commute (u a s 4) (u a s 0) := by
      have t := adjacent cover.toShear 4
      rwa [show (4:ℤ)+1=0+5 by rfl,u_period cover] at t
    rw [before,before2,k,g,MulAut.conj_apply]
    exact contract _ _ _ _ _ (adjacent cover.toShear 3) H
      (adjacent cover.toShear 0) (adjacent cover.toShear 1)
  have D : emb (short x y) * c⁻¹ =
      MulAut.conj (g a s)
        ((k a s * h4⁻¹ * h3 * h4 * g a s)⁻¹) := by
    rw [em_short,c,MulAut.conj_apply]
    group
  rw [D,E,←map_pow,inv_pow,←map_pow,P,map_one,inv_one,map_one]
private theorem short_expand {G : Type*} [Group G] (v t : G) :
    v * (t⁻¹ * v * t) * ((t^2)⁻¹ * v * t^2) * ((t^3)⁻¹ * v * t^3) *
      ((t^4)⁻¹ * v * t^4) = (v*t⁻¹)^5 * t^5 := by
  simp only [pow_succ,pow_zero,one_mul]
  group

theorem short_norm :
    short x y * act^[1] (short x y) * act^[2] (short x y) * act^[3] (short x y) *
      act^[4] (short x y) = z := by
  apply em_inj
  simp only [map_mul emb,em_iter,em_z,pow_one]
  rw [short_expand,short_five,one_mul,c_five]

def shortLift (p : (G × G) × G) : (G × G) × G :=
  (F p.1,p.2 * short p.1.1 p.1.2)

private theorem short_eval (h : Five G) (p : G × G) :
    short p.1 p.2 = ev h p (short x y) := by
  simp only [short,map_mul,map_inv,map_pow,ev_x,ev_y]

theorem shortLift5 (h : Five G) (p : G × G) (v : G) :
    shortLift^[5] (p,v) = (byConj (ev h p z)⁻¹ p,v * ev h p z) := by
  apply Prod.ext
  · exact F5 h p
  · change v * short p.1 p.2 * short (F^[1] p).1 (F^[1] p).2 *
        short (F^[2] p).1 (F^[2] p).2 * short (F^[3] p).1 (F^[3] p).2 *
        short (F^[4] p).1 (F^[4] p).2 = v * ev h p z
    rw [short_eval h,short_eval h,short_eval h,short_eval h,short_eval h]
    rw [ev_iter,ev_iter,ev_iter,ev_iter,←short_norm,map_mul,map_mul,map_mul,map_mul]
    simp only [mul_assoc]

theorem short_iter (h : Five G) (p : G × G) (v : G) (n : ℕ) :
    shortLift^[5*n] (p,v) =
      (byConj ((ev h p z)^n)⁻¹ p,v * (ev h p z)^n) := by
  induction n with
  | zero => simp [byConj_one]
  | succ n ih =>
    let u := ev h p z
    have H : ev h (byConj (u^n)⁻¹ p) z = u := by
      rw [eval_byConj,inv_inv]
      change (u^n)⁻¹ * u * u^n = u
      rw [mul_assoc,←pow_succ',pow_succ,inv_mul_cancel_left]
    rw [Nat.mul_succ,Nat.add_comm,Function.iterate_add_apply,ih,shortLift5 h,H,byConj_mul,
      pow_succ (ev h p z) n,mul_inv_rev,mul_assoc]

theorem shortLift25 (h : Five G) (p : (G × G) × G) : shortLift^[25] p = p := by
  rcases p with ⟨p,v⟩
  rw [show (25:ℕ)=5*5 by rfl,short_iter h,h,inv_one,byConj_one,mul_one]

theorem short_at (h : Five G) (p : G × G) (v : G) :
    shortLift^[5] (p,v) = (p,v) ↔ ev h p z = 1 := by
  rw [shortLift5 h]
  constructor
  · intro e
    have q : v * ev h p z = v := congrArg Prod.snd e
    exact mul_left_cancel (q.trans (mul_one v).symm)
  · intro e
    rw [e,inv_one,byConj_one,mul_one]

theorem short_fifth :
    shortLift^[5] ((x,y),1) = ((x,y),1) ↔ g a s ^ 5 = 1 := by
  have E : ev five (x,y) = MonoidHom.id B := by apply hom_ext <;> simp
  rw [short_at five,E,MonoidHom.id_apply,target]

theorem short_all :
    (∀ p : (B × B) × B, shortLift^[5] p = p) ↔ g a s ^ 5 = 1 := by
  refine ⟨fun e => short_fifth.mp (e _),?_⟩
  rintro h ⟨p,v⟩
  rw [short_at five,target.mpr h,map_one]

#print axioms shortLift25
#print axioms short_all
end Pentagon.Period
