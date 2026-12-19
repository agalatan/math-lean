-- Burnside5/Pentagon/J2.lean
import Burnside5.Pentagon.Identity
import Burnside5.Pentagon.Plane
import Burnside5.Pentagon.Norm

namespace Burnside5

namespace Pentagon.Literal
open PentagonNorm
variable {G K : Type*} [Group G] [Group K] {π : G →* K} {a b s : G}

theorem put_middle {x z A D : G} (xz : Commute x z)
    (pa : Commute (x*z) A) (pd : Commute z D) (n : ℕ) :
    (x^n * (A*D))^5 = 1 ↔ (A * x^n * D)^5 = 1 := by
  have he : MulAut.conj (z^n) (x^n * (A*D)) = A*x^n*D := by
    have q := (pa.pow_left n).eq
    rw [xz.mul_pow] at q
    rw [MulAut.conj_apply,← mul_assoc,← (xz.pow_left n |>.pow_right n).eq,
      ← mul_assoc,q,mul_assoc A, mul_assoc (x^n), (pd.pow_left n).eq]
    group
  rw [← he, ← map_pow, map_eq_one_iff _ (MulAut.conj (z^n)).injective]

theorem middle (h : Cover π a b s) (n : ℕ) :
    ((b⁻¹)^n * (u a s 4 * u a s 2))^5 = 1 ↔
    (u a s 4 * (b⁻¹)^n * u a s 2)^5 = 1 := by
  apply put_middle (z := (u a s 1)⁻¹)
  ·
    have t : Commute b⁻¹ s := by
      have l : Commute s b := by
        have y := h.y
        rw [MulAut.conj_apply] at y
        change s*b=b*s
        exact (mul_inv_eq_iff_eq_mul.mp y)
      exact l.symm.inv_left
    rw [u_one h.toShear]
    exact (Commute.mul_right (Commute.refl _) t).inv_right
  · have t := (Plane.edge40 h).symm.inv_left
    rw [u_zero] at t
    rw [u_one h.toShear,show b⁻¹*(b⁻¹*s)⁻¹=s⁻¹ by
      have y := h.y
      rw [MulAut.conj_apply] at y
      have l : b⁻¹*s⁻¹*b=s⁻¹ := by
        calc _ = b⁻¹*s⁻¹*(s*b*s⁻¹) := by rw [y]
             _ = _ := by group
      rw [mul_inv_rev,inv_inv,←mul_assoc,l]]
    exact t
  · exact (adjacent h.toShear 1).inv_left

theorem product_good {x y : G} (p : Plane.Good x y) : (x*y)^5=1 := by
  apply p
  exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))

theorem c_form (h : Shear a b s) : u a s 0 * (u a s 1)⁻¹ = b := by
  rw [u_zero,u_one h];group

theorem positive (h : Cover π a b s) : (b⁻¹*(u a s 4*u a s 2))^5=1 := by
  have e := (middle h 1)
  rw [pow_one] at e
  apply e.mpr
  have p := J1_shear h
  rw [(Plane.node_formulas h).1,c_form h.toShear] at p
  exact p

theorem negative (h : Cover π a b s) : ((b⁻¹)⁻¹*(u a s 4*u a s 2))^5=1 := by

  have d : Commute b (u a s 1) := by
    rw [← c_form h.toShear]
    exact (adjacent h.toShear 0).mul_left (Commute.refl _).inv_left
  have e := put_middle (x:=b) (z:=u a s 1) (A:=u a s 4) (D:=u a s 2) d
    (by rw [← c_form h.toShear];rw [mul_assoc,inv_mul_cancel,mul_one];exact (Plane.edge40 h).symm) (adjacent h.toShear 1) 1
  rw [pow_one] at e
  rw [inv_inv,e,mul_assoc,← c_form h.toShear,← (Plane.node_formulas h).2]
  exact product_good (Plane.six_pairs h).2.2.2.1

def piece0 (a b : G) := a*b*a⁻¹*b⁻¹*a⁻¹*b⁻¹*a*b⁻¹*b⁻¹
def piece1 (a b : G) := a*b*a⁻¹*b*a⁻¹*b⁻¹*a*b
def piece2 (a b : G) := a*b*a⁻¹*b⁻¹*b⁻¹*a⁻¹*b⁻¹*a*b⁻¹
def piece3 (a b : G) := a*b*a⁻¹*a⁻¹*b⁻¹*a*b*b
def piece4 (a b : G) := a*b*a⁻¹*b*b*a⁻¹*b⁻¹*a
def J2 (a b : G) := a*a*b*a⁻¹*b⁻¹*a⁻¹*b⁻¹*a*b⁻¹*b⁻¹*a*b*a⁻¹*b*a⁻¹*b⁻¹*a*b*a*b*a⁻¹*b⁻¹*b⁻¹*a⁻¹*b⁻¹*a*b⁻¹*a*b*a⁻¹*a⁻¹*b⁻¹*a*b*b*a*b*a⁻¹*b*b*a⁻¹*b⁻¹
theorem step0 (h : Cover π a b s) : MulAut.conj s (piece0 a b) = piece3 a b := by
  simp only [piece0,piece3,map_mul,map_inv,h.x,h.y]
  group
  rw [show b^(-3 : ℤ) = b*b from by
    calc _ = b^(-3 : ℤ)*b^5 := by rw [h.ker b h.proj_b,mul_one]
         _ = _ := by simp only [pow_succ,pow_zero,one_mul]; group; rw [show (2:ℤ)=↑(2:ℕ) by rfl,zpow_natCast,pow_two]]
  simp only [mul_assoc]

theorem step1 (h : Cover π a b s) : MulAut.conj s (piece1 a b) = piece4 a b := by
  simp only [piece1,piece4,map_mul,map_inv,h.x,h.y]
  group

theorem step2 (h : Cover π a b s) : MulAut.conj s (piece2 a b) = piece0 a b := by
  simp only [piece2,piece0,map_mul,map_inv,h.x,h.y]
  group

theorem step3 (h : Cover π a b s) : MulAut.conj s (piece3 a b) = piece1 a b := by
  simp only [piece3,piece1,map_mul,map_inv,h.x,h.y]
  group

theorem step4 (h : Cover π a b s) : MulAut.conj s (piece4 a b) = piece2 a b := by
  simp only [piece4,piece2,map_mul,map_inv,h.x,h.y]
  group
  rw [show b^(-2 : ℤ) = b*b*b from by
    calc _ = b^(-2 : ℤ)*b^5 := by rw [h.ker b h.proj_b,mul_one]
         _ = _ := by simp only [pow_succ,pow_zero,one_mul]; group; rw [show (3:ℤ)=↑(3:ℕ) by rfl,zpow_natCast,pow_succ,pow_two]]
  simp only [mul_assoc]

theorem start (h : Cover π a b s) :
    u a s 4 * (b⁻¹)^2 * u a s 2 = piece0 a b * s^2 := by
  rw [show (4:ℤ)= -1+5 by rfl,u_period h,u_neg_one h.toShear,u_two h.toShear]
  calc _ = (a*b*a⁻¹) * MulAut.conj s ((b⁻¹)^2*(a⁻¹*b⁻¹*a*b⁻¹)) * s^2 := by
              rw [MulAut.conj_apply,pow_two];group
       _ = _ := by simp only [piece0,map_mul,map_inv,h.x,h.y,pow_two];group

theorem rotate : J2 a b = a*(piece0 a b * piece1 a b * piece2 a b * piece3 a b * piece4 a b)*a⁻¹ := by
  simp only [J2,piece0,piece1,piece2,piece3,piece4,mul_assoc,mul_inv_cancel,mul_one]

def equality (H X : G) : Prop :=
  PentagonNorm.T X (orbit H X 1) (orbit H X 2) =
  PentagonNorm.U X (orbit H X 1) (orbit H X 2) (orbit H X 3) (orbit H X 4)

theorem J2_cover (h : Cover π a b s) :
    J2 a b = 1 ↔ equality (u a s 4 * u a s 2) b⁻¹ := by
  have E := PentagonNorm.reduce _ _ (product_good (Plane.six_pairs h).1)
    (positive h) (negative h)
  rw [middle h 2,start h, expand5 _ (piece1 a b) (piece2 a b) (piece3 a b) (piece4 a b)] at E
  · rw [rotate,← MulAut.conj_apply,map_eq_one_iff _ (MulAut.conj a).injective]
    exact E
  · rw [pow_right_comm,h.torsion,one_pow]
  · rw [pow_two,map_mul,MulAut.mul_apply,step0 h,step3 h]
  · rw [pow_two,map_mul,MulAut.mul_apply,step1 h,step4 h]
  · rw [pow_two,map_mul,MulAut.mul_apply,step2 h,step0 h]
  · rw [pow_two,map_mul,MulAut.mul_apply,step3 h,step1 h]

end Pentagon.Literal
namespace Pentagon.Realization
open Pentagon.Literal
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
theorem literal_J2_iff :
    J2 x y = 1 ↔ equality (u (incl x) s 4 * u (incl x) s 2) (incl y)⁻¹ := by
  rw [← map_eq_one_iff incl (show Function.Injective incl from SemidirectProduct.inl_injective)]
  simpa only [J2,map_mul,map_inv] using J2_cover cover
end Pentagon.Realization

end Burnside5
