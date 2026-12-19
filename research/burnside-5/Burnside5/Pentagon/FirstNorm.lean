-- burnside-5/Burnside5/Pentagon/FirstNorm.lean
import Burnside5.Pentagon.LiftPeriod

namespace Burnside5

/-! A short correction for the central ambiguity. -/
namespace Pentagon.Period
open Realization Primitive Commuting
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def uWord {G : Type*} [Group G] (a h : G) :=
  a^2 * h⁻¹ * a^2 * h * (a^2)⁻¹ * h * (a^2)⁻¹ * h^2

private abbrev vertex := u a s

private theorem nextV (i : ℤ) : MulAut.conj a⁻¹ (vertex i) = vertex (i+1) := by
  have t := Pentagon.shift (a:=a) (s:=s) i 1
  rw [zpow_one] at t
  exact t

private theorem backV (i : ℤ) : MulAut.conj (a^2) (vertex i) = vertex (i-2) := by
  have t := Pentagon.shift (a:=a) (s:=s) i (-2)
  rw [show (-2:ℤ) = - (↑(2:ℕ) : ℤ) by rfl,zpow_neg,zpow_natCast,inv_inv] at t
  exact t

private theorem v5 : vertex 5 = vertex 0 := u_period cover 0
private theorem v6 : vertex 6 = vertex 1 := u_period cover 1
private theorem v7 : vertex 7 = vertex 2 := u_period cover 2
private theorem v4 : vertex (-1) = vertex 4 := (u_period cover (-1)).symm

private theorem defect :
    (vertex 0)⁻¹ * vertex 3 * (vertex 1)⁻¹ * vertex 4 * (vertex 2)⁻¹ * vertex 0 *
    (vertex 3)⁻¹ * vertex 1 * (vertex 4)⁻¹ * vertex 2 = 1 := by
  let d (i : ℤ) := (vertex i)⁻¹ * vertex (i+3)
  have f (i : ℤ) : MulAut.conj a⁻¹ (d i) = d (i+1) := by
    simp only [d,map_mul (MulAut.conj a⁻¹),map_inv (MulAut.conj a⁻¹),nextV,show i+3+1=i+1+3 by omega]
  have A : (a⁻¹)^5 = 1 := cover.ker _ (by rw [map_inv,cover.proj_a,inv_one])
  have e : (d 0*a⁻¹)^5 = 1 := by
    apply cover.ker
    simp only [d,vertex,map_mul,map_inv,proj_u cover,cover.proj_a,inv_one,inv_mul_cancel,mul_one]
  rw [expand5 _ _ _ _ _ _ A (f 0) (f 1) (f 2) (f 3)] at e
  have r : d 0 * d 1 * d 2 * d 3 * d 4 = 1 := e
  unfold d at r
  rw [show (2:ℤ)+3=5 by rfl,v5,show (3:ℤ)+3=6 by rfl,v6,show (4:ℤ)+3=7 by rfl,v7] at r
  simpa only [mul_assoc,show (0:ℤ)+3=3 by rfl,show (1:ℤ)+3=4 by rfl] using r

private theorem collapse {G : Type*} [Group G] (u v w r t : G)
    (ut : Commute u t) (vw : Commute v w) (wr : Commute w r)
    (e : u⁻¹*r*v⁻¹*t*w⁻¹*u*r⁻¹*v*t⁻¹*w=1) :
    (t*u*v⁻¹*w⁻¹)⁻¹ * (w*r*t⁻¹*u⁻¹) * (t*u*v⁻¹*w⁻¹) * (r*w*u⁻¹*w*t⁻¹)⁻¹ =
       MulAut.conj w (MulAut.conj v (MulAut.conj t⁻¹ w⁻¹)) := by
  have P : w*r*(t⁻¹*u⁻¹*t*u)*v⁻¹*w⁻¹ = r*v⁻¹ := by
    rw [ut.symm.inv_left.inv_right.eq]
    calc _ = w*r*v⁻¹*w⁻¹ := by group
         _ = r*(w*v⁻¹)*w⁻¹ := by rw [wr.eq]; group
         _ = _ := by rw [vw.symm.inv_right.eq]; group
  calc _ = w*v*(u⁻¹*t⁻¹)*(w*r*(t⁻¹*u⁻¹*t*u)*v⁻¹*w⁻¹)*t*w⁻¹*u*(w⁻¹*r⁻¹) := by group
       _ = w*v*t⁻¹*(u⁻¹*r*v⁻¹*t*w⁻¹*u*r⁻¹*v*t⁻¹*w)*w⁻¹*t*v⁻¹*w⁻¹ := by
         rw [P,ut.inv_left.inv_right.eq,wr.inv_left.inv_right.eq]
         group
       _ = _ := by rw [e]; simp only [MulAut.conj_apply]; group

private theorem conjugates {G : Type*} [Group G] (v h g : G) :
    (v * h⁻¹ * v * h * v⁻¹ * h * v⁻¹ * h^2) * (g * h^2)⁻¹ =
    (MulAut.conj v h)⁻¹ * MulAut.conj (v*v) h * MulAut.conj v h * g⁻¹ := by
  simp only [MulAut.conj_apply,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left,mul_inv_cancel_left]

private theorem moved :
    uWord a (k a s) * c⁻¹ =
      MulAut.conj (vertex 2) (MulAut.conj (vertex 1) (MulAut.conj (vertex 4)⁻¹ (vertex 2)⁻¹)) := by
  have t : Commute (vertex 0) (vertex 4) := by
    have e : Commute (vertex 4) (vertex 5) := adjacent cover.toShear 4
    rw [v5] at e
    exact e.symm
  have E : MulAut.conj (a^2) (k a s) = vertex 4 * vertex 0 * (vertex 1)⁻¹ * (vertex 2)⁻¹ := by
    change MulAut.conj (a^2) (vertex 1 * vertex 2 * (vertex 3)⁻¹ * (vertex 4)⁻¹) = _
    simp only [map_mul,map_inv,backV,show (1:ℤ)-2= -1 by rfl,v4]
    rfl
  have F : MulAut.conj ((a^2)*(a^2)) (k a s) =
      vertex 2 * vertex 3 * (vertex 4)⁻¹ * (vertex 0)⁻¹ := by
    rw [←pow_two,←pow_mul,show (2:ℕ)*2=4 by rfl,
      Commuting.fourth (cover.ker a cover.proj_a)]
    change MulAut.conj a⁻¹ (vertex 1 * vertex 2 * (vertex 3)⁻¹ * (vertex 4)⁻¹) = _
    simp only [map_mul (MulAut.conj a⁻¹),map_inv (MulAut.conj a⁻¹),nextV,show (4:ℤ)+1=5 by rfl,v5]
    rfl
  calc _ = (MulAut.conj (a^2) (k a s))⁻¹ * MulAut.conj ((a^2)*(a^2)) (k a s) *
                MulAut.conj (a^2) (k a s) * (g a s)⁻¹ := conjugates (a^2) (k a s) (g a s)
       _ = _ := by
         rw [E,F]
         exact collapse _ _ _ _ _ t (adjacent cover.toShear 1) (adjacent cover.toShear 2)
           defect

theorem u_cancel : (uWord a (k a s) * c⁻¹)^5 = 1 := by
  rw [moved,←map_pow,←map_pow,←map_pow,inv_pow]
  have t : vertex 2 ^ 5 = 1 := u_torsion cover.toShear 2
  rw [t,inv_one,map_one,map_one,map_one]

end Pentagon.Period

end Burnside5
