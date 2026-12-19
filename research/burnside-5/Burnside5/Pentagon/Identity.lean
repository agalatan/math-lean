-- Burnside5/Pentagon/Identity.lean
import Burnside5.Pentagon.Realization

namespace Burnside5

namespace Pentagon
variable {G K : Type*} [Group G] [Group K] {π : G →* K} {a b s : G}

def J1 (a b : G) := a*a*b*a⁻¹*a⁻¹*b⁻¹*a*b⁻¹*b⁻¹*a*b*a⁻¹*b*b*a⁻¹*b⁻¹*a*b*a*b*a⁻¹*b⁻¹*a⁻¹*b⁻¹*a*b⁻¹*a*b*a⁻¹*b*a⁻¹*b⁻¹*a*b*b*a*b*a⁻¹*b⁻¹*b⁻¹*a⁻¹*b⁻¹
def D0 (a b : G) := a*b*a⁻¹*a⁻¹*b⁻¹*a*b⁻¹*b⁻¹
def D1 (a b : G) := a*b*a⁻¹*b*b*a⁻¹*b⁻¹*a*b
def D2 (a b : G) := a*b*a⁻¹*b⁻¹*a⁻¹*b⁻¹*a*b⁻¹
def D3 (a b : G) := a*b*a⁻¹*b*a⁻¹*b⁻¹*a*b*b
def D4 (a b : G) := a*b*a⁻¹*b⁻¹*b⁻¹*a⁻¹*b⁻¹*a

theorem first_piece (h : Shear a b s) : fp a s 0 * u a s 2 = D0 a b * s^2 := by
  rw [fp_zero h,u_two h]
  calc _ = Z a b * (MulAut.conj s (a⁻¹*b⁻¹*a*b⁻¹))*s^2 := by
             rw [MulAut.conj_apply,pow_two]; group
       _ = _ := by simp only [map_mul,map_inv,h.x,h.y,Z,D0,pow_two]; group

theorem step0 (h : Cover π a b s) : MulAut.conj s (D0 a b) = D3 a b := by
  simp only [D0,D3,map_mul,map_inv,h.x,h.y]
  group
  rw [show b^(-3 : ℤ) = b*b from by
    calc _ = b^(-3 : ℤ)*b^5 := by rw [h.ker b h.proj_b,mul_one]
         _ = _ := by simp only [pow_succ,pow_zero,one_mul]; group; rw [show (2:ℤ)=↑(2:ℕ) by rfl,zpow_natCast,pow_two]]
  simp only [mul_assoc]

theorem step1 (h : Cover π a b s) : MulAut.conj s (D1 a b) = D4 a b := by
  simp only [D1,D4,map_mul,map_inv,h.x,h.y]
  group
  rw [show b^(-2 : ℤ) = b*b*b from by
    calc _ = b^(-2 : ℤ)*b^5 := by rw [h.ker b h.proj_b,mul_one]
         _ = _ := by simp only [pow_succ,pow_zero,one_mul]; group; rw [show (3:ℤ)=↑(3:ℕ) by rfl,zpow_natCast,pow_succ,pow_two]]
  simp only [mul_assoc]

theorem step2 (h : Cover π a b s) : MulAut.conj s (D2 a b) = D0 a b := by
  simp only [D2,D0,map_mul,map_inv,h.x,h.y]
  group

theorem step3 (h : Cover π a b s) : MulAut.conj s (D3 a b) = D1 a b := by
  simp only [D3,D1,map_mul,map_inv,h.x,h.y]
  group

theorem step4 (h : Cover π a b s) : MulAut.conj s (D4 a b) = D2 a b := by
  simp only [D4,D2,map_mul,map_inv,h.x,h.y]
  group

theorem rotate : J1 a b = a*(D0 a b * D1 a b * D2 a b * D3 a b * D4 a b)*a⁻¹ := by
  simp only [J1,D0,D1,D2,D3,D4,mul_assoc,mul_inv_cancel,mul_one]

theorem expand5 (x a b c d t : G) (ht : t^5 = 1)
    (hx : MulAut.conj t x = a) (ha : MulAut.conj t a = b)
    (hb : MulAut.conj t b = c) (hc : MulAut.conj t c = d) : (x*t)^5 = x*a*b*c*d := by
  let f := MulAut.conj t
  calc _ = x * f x * f (f x) * f (f (f x)) * f (f (f (f x))) * t^5 := by
            simp only [f,pow_succ,pow_zero,one_mul,MulAut.conj_apply]; group
       _ = _ := by unfold f; rw [hx,ha,hb,hc,ht,mul_one]

theorem J1_cover (h : Cover π a b s) : J1 a b = 1 := by
  have H := J1_shear h
  rw [first_piece h.toShear,expand5 _ (D1 a b) (D2 a b) (D3 a b) (D4 a b)] at H
  · rw [rotate,H,mul_one,mul_inv_cancel]
  · rw [pow_right_comm,h.torsion,one_pow]
  · rw [pow_two,map_mul,MulAut.mul_apply,step0 h,step3 h]
  · rw [pow_two,map_mul,MulAut.mul_apply,step1 h,step4 h]
  · rw [pow_two,map_mul,MulAut.mul_apply,step2 h,step0 h]
  · rw [pow_two,map_mul,MulAut.mul_apply,step3 h,step1 h]

namespace Realization
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem concrete : J1 x y = 1 := by
  apply (show Function.Injective incl from SemidirectProduct.inl_injective)
  simpa only [J1,map_mul,map_inv,map_one] using J1_cover cover

theorem J1_all (h : Five G) (v w : G) : J1 v w = 1 := by
  simpa only [J1,map_mul,map_inv,map_one,lift_x,lift_y] using congrArg (lift h v w) concrete

end Realization
end Pentagon

end Burnside5
