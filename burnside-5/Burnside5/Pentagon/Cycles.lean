-- Burnside5/Pentagon/Cycles.lean
import Burnside5.Pentagon.LiftPeriod
import Mathlib.Dynamics.PeriodicPts.Defs

namespace Burnside5

namespace Pentagon.Period
set_option maxHeartbeats 1500000
open Realization Primitive Function
variable {G : Type*} [Group G]

theorem fixed_F (h : Five G) (p : G × G) (e : F p = p) : p.2 = 1 := by
  let a := p.1^2
  let b := p.2 * p.1
  have E : p.2⁻¹ * a⁻¹ * p.2 * a⁻¹ * p.2⁻¹ = p.1 := congrArg Prod.fst e
  have q : p.2 * p.1 * p.2 = a⁻¹ * p.2 * a⁻¹ := by
    conv => lhs; rw [←E]
    group
  have t : a * b^2 * a = b := by
    calc _ = a * (p.2 * p.1 * p.2) * p.1 * a := by unfold b; rw [pow_two]; group
         _ = _ := by rw [q]; unfold a b; group
  have u : (a * b^2)^2 = b^3 := by
    rw [pow_two (a*b^2),← mul_assoc,t,←pow_succ']
  have v : a * b^2 = b⁻¹ := by
    calc _ = ((a*b^2)^2)^3 := by
               rw [←pow_mul,show (2:ℕ)*3=5+1 by rfl,pow_succ (a*b^2) 5,h,one_mul]
         _ = b⁻¹ := by
               rw [u,←pow_mul,show (3:ℕ)*3=5+4 by rfl,pow_add,h,one_mul,
                 show (4:ℕ)=2*2 by rfl,pow_mul,fourth h]
  have z1 : a = b^2 := by
    apply mul_right_cancel (b:=b^2)
    rw [v,←pow_two,fourth h]
  have z2 : p.1 = b := by
    have d := congrArg (fun w : G => w^2) z1
    change (p.1^2)^2 = (b^2)^2 at d
    rwa [fourth h,fourth h,inv_inj] at d
  exact mul_right_cancel ((show p.2 * p.1 = p.1 from z2.symm).trans (one_mul p.1).symm)

theorem iter_project (h : Five G) (p : G × G) (n : ℕ) (e : (liftF h)^[n] (p,1) = (p,1)) :
    IsPeriodicPt F n p := by
  have s : Semiconj Prod.fst (liftF h) F := fun _ => rfl
  have q := s.iterate_right n (p,1)
  rw [e] at q
  exact q.symm

theorem F25 (h : Five G) (p : G × G) : IsPeriodicPt F 25 p :=
  iter_project h p 25 (liftF25 h _)

theorem fixed_R4 (h : Five G) (p : G × G) (e : R^[4] p = p) : p.2 = 1 := by
  have E : IsPeriodicPt F 2 p := by
    change F (F p) = p
    have H : F (F (R (R (R (R p))))) = p := by
      rw [FR2 h,←R_flip,←R_flip,FR2 h]
      simp [flip]
    change R (R (R (R p))) = p at e
    rwa [e] at H
  exact fixed_F h p (show IsPeriodicPt F 1 p from E.gcd (F25 h p))

theorem undo (h : Five G) (p : G × G) : rev (changePair p) = p := by
  unfold rev changePair
  dsimp
  rw [inv_pow,fourth h,inv_inv]
  simp [mul_assoc]

theorem fixed_T4 (h : Five G) (p : G × G) (t : T^[4] p = p) : p.2 = 1 := by
  have s : Semiconj (changePair (G:=G)) R T := fun q => (change_R q).symm
  have e := s.iterate_right 4 (rev p)
  rw [rev_ok h,t] at e
  have q := congrArg rev e
  rw [undo h] at q
  have f : p.2^2 = 1 := fixed_R4 h _ q
  have g := fourth h p.2
  rw [f,one_pow] at g
  exact inv_eq_one.mp g.symm

theorem cycles (h : Five G) (p : G × G) (ne : p.2 ≠ 1) :
    minimalPeriod T p = 20 ∨ minimalPeriod T p = 100 := by
  have H := (show IsPeriodicPt T 100 p from hundredth h p).minimalPeriod_dvd
  have e : ¬ minimalPeriod T p ∣ 4 :=
    fun d => ne (fixed_T4 h p (isPeriodicPt_iff_minimalPeriod_dvd.mpr d))
  have small : ∀ i : Fin 101, i.val ∣ 100 → ¬ i.val ∣ 4 →
      i.val = 20 ∨ i.val = 100 ∨ i.val ∣ 50 := by decide
  rcases small ⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide : 0 < 100) H)⟩ H e with h1|h2|h3
  · exact Or.inl h1
  · exact Or.inr h2
  · have E : T^[50] p = p := isPeriodicPt_iff_minimalPeriod_dvd.mpr h3
    have step (n : ℕ) : (T^[4*n] p).2 = p.2 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Nat.mul_succ,Nat.add_comm,iterate_add_apply]
        change ((((T^[4*n] p).2 ^ 2)^2)^2)^2 = p.2
        rw [ih,fourth h,fourth h,inv_inv]
    have f : (T^[50] p).2 = p.2⁻¹ := by
      rw [show (50:ℕ)=2+4*12 by rfl,iterate_add_apply]
      change ((T^[4*12] p).2 ^ 2)^2 = p.2⁻¹
      rw [step,fourth h]
    rw [E] at f
    have d : p.2^2 = 1 := by rw [pow_two,←eq_inv_iff_mul_eq_one];exact f
    have u := fourth h p.2
    rw [d,one_pow] at u
    exact (ne (inv_eq_one.mp u.symm)).elim

end Pentagon.Period

end Burnside5
