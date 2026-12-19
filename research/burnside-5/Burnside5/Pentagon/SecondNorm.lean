-- burnside-5/Burnside5/Pentagon/SecondNorm.lean
import Burnside5.Pentagon.LiftPeriod

namespace Burnside5

/-! The second coefficient in the primitive marking.
After cancellation its signed word lies in a vertex centralizer up to conjugacy. -/
namespace Pentagon.Period
open Realization Primitive Commuting

def vWord {G : Type*} [Group G] (a h : G) := h * (a^2)⁻¹ * h^2 * a^2 * h^3

private def h2 := u a s 3 * u a s 4 * (u a s 0)⁻¹ * (u a s 1)⁻¹

private theorem k_shift : (a^2)⁻¹ * k a s * a^2 = h2 := by
  have E : MulAut.conj (a^(2:ℤ))⁻¹ (k a s) = h2 := by
    unfold k
    rw [map_mul,map_mul,map_mul,map_inv (MulAut.conj (a^(2:ℤ))⁻¹),
        map_inv (MulAut.conj (a^(2:ℤ))⁻¹),shift,shift,shift,shift,
        show (3:ℤ)+2=0+5 by rfl,show (4:ℤ)+2=1+5 by rfl,u_period cover,u_period cover]
    rfl
  rwa [MulAut.conj_apply,inv_inv,show (2:ℤ)=↑(2:ℕ) by rfl,zpow_natCast] at E

private theorem coefficient :
    vWord a (k a s) * c⁻¹ = (k a s * h2) * h2 * k a s * (g a s)⁻¹ := by
  rw [vWord,c,←k_shift]
  simp only [pow_succ,pow_zero,one_mul]
  group

section
variable {G : Type*} [Group G] {p q r d e : G}

private theorem first_two (pq : Commute p q) (qr : Commute q r) (de : Commute d e) :
    (q*r*d⁻¹*e⁻¹) * (d*e*p⁻¹*q⁻¹) = r*p⁻¹ := by
  rw [de.eq,qr.eq]
  calc _ = r * (q*p⁻¹) * q⁻¹ := by group
       _ = _ := by rw [←pq.inv_left.eq]; group

private theorem last_three (rd : Commute r d) (p q e : G) :
    (r*p⁻¹) * (d*e*p⁻¹*q⁻¹) * (q*r*d⁻¹*e⁻¹) * (d*r*p⁻¹*r*e⁻¹)⁻¹ =
        MulAut.conj r (p⁻¹*d*e*p⁻¹*d⁻¹*p*d⁻¹) := by
  rw [MulAut.conj_apply]
  calc _ = r*p⁻¹*d*e*p⁻¹*(r*d⁻¹)*r⁻¹*p*(r⁻¹*d⁻¹) := by group
       _ = _ := by rw [rd.inv_right.eq,rd.inv_left.inv_right.eq]; group

private theorem central_word (ep : Commute e p) (ed : Commute e d) :
    Commute (p⁻¹*d*e*p⁻¹*d⁻¹*p*d⁻¹) e := by
  have P := ep.symm
  have D := ed.symm
  exact (((((P.inv_left.mul_left D).mul_left (Commute.refl e)).mul_left
    P.inv_left).mul_left D.inv_left).mul_left P).mul_left D.inv_left

end

theorem v_cancel : (vWord a (k a s) * c⁻¹)^5=1 := by
  have t := cover.toShear
  have e01 : Commute (u a s 0) (u a s 1) := adjacent t 0
  have e12 : Commute (u a s 1) (u a s 2) := adjacent t 1
  have e23 : Commute (u a s 2) (u a s 3) := adjacent t 2
  have e34 : Commute (u a s 3) (u a s 4) := adjacent t 3
  have e40 : Commute (u a s 4) (u a s 0) := by
    have H := adjacent t 4
    rwa [show (4:ℤ)+1=0+5 by rfl,u_period cover] at H
  have cyc : ∀ x, ∃ n : ℕ, proj x = proj (u a s 4) ^ n := by
    rw [proj_u cover]; exact cover.cyclic
  have W := centralizer_five proj cover.ker (u_torsion t 4) cyc (central_word e40 e34.symm)
  rw [coefficient,k,h2,g,first_two e01 e12 e34,last_three e23,←map_pow,W,map_one]

end Pentagon.Period

end Burnside5
