-- Burnside5/Pentagon/Period.lean
import Burnside5.Pentagon.Primitive

namespace Burnside5

namespace Pentagon.Period
open Realization Primitive
variable {G : Type*} [Group G]

def F (p : G × G) : G × G := (p.2⁻¹ * (p.1^2)⁻¹ * p.2 * (p.1^2)⁻¹ * p.2⁻¹,p.2)
def R (p : G × G) : G × G := ((p.2⁻¹ * p.1 * p.2⁻¹)^2,p.2^2)
def T (p : G × G) : G × G := ((p.1 * p.2)^2,p.2^2)
def flip (p : G × G) : G × G := (p.1⁻¹,p.2⁻¹)
def changePair (p : G × G) : G × G := (p.2 * p.1 * p.2⁻¹,(p.2^2)⁻¹)
def rev (p : G × G) : G × G := ((p.2^2)⁻¹ * p.1 * p.2^2,p.2^2)
def byConj (u : G) (p : G × G) : G × G := (u * p.1 * u⁻¹,u * p.2 * u⁻¹)

theorem fourth (h : Five G) (u : G) : (u^2)^2 = u⁻¹ := by
  rw [← pow_mul,show (2:ℕ)*2=4 by rfl,eq_inv_iff_mul_eq_one,← pow_succ,h]

theorem rev_ok (h : Five G) (p : G × G) : changePair (rev p) = p := by
  apply Prod.ext
  · simp [rev,changePair,mul_assoc]
  · change ((p.2^2)^2)⁻¹ = p.2
    rw [fourth h,inv_inv]

theorem change_R (p : G × G) : T (changePair p) = changePair (R p) := by
  apply Prod.ext <;> simp only [T,changePair,R,pow_two] <;> group
theorem FR2 (h : Five G) (p : G × G) : F (R (R p)) = flip p := by
  apply Prod.ext
  · let t := p.2⁻¹ * p.1 * p.2⁻¹
    let r := (p.2^2)⁻¹ * t^2 * (p.2^2)⁻¹
    change ((p.2^2)^2)⁻¹ * ((r^2)^2)⁻¹ * (p.2^2)^2 * ((r^2)^2)⁻¹ * ((p.2^2)^2)⁻¹ = p.1⁻¹
    rw [fourth h,fourth h,inv_inv,inv_inv]
    have f : (p.2^2)⁻¹ * p.2⁻¹ * (p.2^2)⁻¹ = 1 := by
      calc _ = (p.2^5)⁻¹ := by group
           _ = _ := by rw [h,inv_one]
    calc _ = p.2⁻¹ * t^2 * ((p.2^2)⁻¹ * p.2⁻¹ * (p.2^2)⁻¹) * t^2 * p.2⁻¹ := by unfold r; group
         _ = p.2⁻¹ * (t^2)^2 * p.2⁻¹ := by rw [f]; group
         _ = _ := by rw [fourth h]; unfold t; group
  · exact fourth h _
theorem R_flip (p : G × G) : R (flip p) = flip (R p) := by
  apply Prod.ext <;> simp only [R,flip,pow_two,mul_inv_rev,inv_inv,mul_assoc]

theorem R_surj (h : Five G) : Function.Surjective (R (G:=G)) := by
  rintro ⟨u,v⟩
  have e (w : G) : (w^3)^2 = w := by
    rw [←pow_mul,show (3:ℕ)*2=5+1 by rfl,pow_succ,h,one_mul]
  refine ⟨(v^3 * u^3 * v^3,v^3),?_⟩
  apply Prod.ext
  · change ((v^3)⁻¹ * (v^3 * u^3 * v^3) * (v^3)⁻¹)^2 = u
    rw [mul_assoc (v^3) (u^3),inv_mul_cancel_left,mul_inv_cancel_right,e]
  · exact e _

theorem R2F (h : Five G) (p : G × G) : R (R (F p)) = flip p := by
  obtain ⟨b,rfl⟩ := R_surj h p
  obtain ⟨a,rfl⟩ := R_surj h b
  rw [FR2 h,R_flip,R_flip]

theorem R10F5 (h : Five G) (p : G × G) : R^[10] (F^[5] p) = flip p := by
  change R (R (R (R (R (R (R (R (R (R (F (F (F (F (F p)))))))))))))) = _
  simp only [R2F h,R_flip]
  simp [flip]

theorem byConj_mul (u v : G) (p : G × G) : byConj u (byConj v p) = byConj (u*v) p := by
  apply Prod.ext <;> simp only [byConj] <;> group

theorem byConj_one (p : G × G) : byConj 1 p = p := by simp [byConj]

theorem R_conj (u : G) : Function.Commute (R (G:=G)) (byConj u) := by
  intro p
  apply Prod.ext <;> simp only [R,byConj,pow_two] <;> group

theorem flip_conj (u : G) (p : G × G) : flip (byConj u p) = byConj u (flip p) := by
  apply Prod.ext <;> simp only [flip,byConj] <;> group
theorem R20 (h : Five G) (p : G × G) (u : G)
    (hu : F^[5] p = byConj u⁻¹ p) : R^[20] p = byConj (u^2) p := by
  have H := R10F5 h p
  rw [hu, (R_conj u⁻¹).iterate_left 10 p] at H
  have e : R^[10] p = byConj u (flip p) := by
    rw [←H,byConj_mul,mul_inv_cancel,byConj_one]
  rw [show (20:ℕ) = 10+10 by rfl,Function.iterate_add_apply,e,(R_conj u).iterate_left 10 (flip p)]
  have t : Function.Commute (R (G:=G)) flip := R_flip
  rw [t.iterate_left 10 p,e,flip_conj,byConj_mul,pow_two]
  simp [flip]

theorem T20 (h : Five G) (p : G × G) (u : G)
    (hu : F^[5] (rev p) = byConj u⁻¹ (rev p)) : T^[20] p = byConj (u^2) p := by
  have e : Function.Semiconj (changePair (G:=G)) R T := fun q => (change_R q).symm
  have t (v : G) (q : G × G) : changePair (byConj v q) = byConj v (changePair q) := by
    apply Prod.ext <;> simp only [byConj,changePair,pow_two] <;> group
  have H := e.iterate_right 20 (rev p)
  rw [R20 h _ _ hu,t,rev_ok h] at H
  exact H.symm

theorem T_conj (u : G) : Function.Commute (T (G:=G)) (byConj u) := by
  intro p
  apply Prod.ext <;> simp only [T,byConj,pow_two] <;> group

theorem orbit (h : Five G) (p : G × G) (u : G)
    (hu : F^[5] (rev p) = byConj u⁻¹ (rev p)) : T^[100] p = p := by
  have e (n : ℕ) : T^[20*n] p = byConj ((u^2)^n) p := by
    induction n with
    | zero => simp [byConj_one]
    | succ n ih =>
      rw [Nat.mul_succ, Nat.add_comm,Function.iterate_add_apply,ih,
        (T_conj _).iterate_left 20 p,T20 h p u hu,byConj_mul,pow_succ (u^2) n]
  rw [show (100:ℕ) = 20*5 by rfl,e,h,byConj_one]
end Pentagon.Period

end Burnside5
