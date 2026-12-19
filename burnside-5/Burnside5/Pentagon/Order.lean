-- burnside-5/Burnside5/Pentagon/Order.lean
import Burnside5.Pentagon.ShortLift
import Burnside5.Pentagon.Cycles

/-! A two-step orbit in the shear extension has fifth power one. -/
namespace Pentagon.Period
open Realization Primitive Commuting
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {G : Type*} [Group G]

private abbrev v := u a s

private theorem rot (i j : ℤ) :
    MulAut.conj (a^j)⁻¹ (v i) = v (i+j) := Pentagon.shift _ _

private theorem c1 : (k a s)⁻¹ * c = g a s * k a s := by
  rw [c,← mul_assoc,← signed_pair.inv_right.eq]
  group

private theorem c2 : k a s * c =
    v 2 * v 3 * (v 0)⁻¹ * v 3 * (v 1)⁻¹ * (v 4 * v 3 * (v 2)⁻¹ * (v 1)⁻¹) := by
  have E : k a s * c = g a s * (k a s)⁻¹ * (k a s)⁻¹ := by
    have H : k a s * k a s ^ 2 = (k a s)⁻¹ * (k a s)⁻¹ := by
      rw [←pow_succ',←pow_two,inv_pow,eq_inv_iff_mul_eq_one,←pow_add]
      exact k_five cover
    rw [c,← mul_assoc,← signed_pair.eq,mul_assoc,H,mul_assoc]
  have F : g a s * (k a s)⁻¹ = v 2 * v 3 * (v 0)⁻¹ * v 3 * (v 1)⁻¹ := by
    have t : Commute (v 2) (v 3) := adjacent cover.toShear 2
    calc _ = (v 3 * v 2) * (v 0)⁻¹ * (v 2 * v 3 * (v 2)⁻¹) * (v 1)⁻¹ := by
               unfold g k v
               group
         _ = _ := by rw [t.eq,mul_inv_cancel_right]
  rw [E,F]
  have e : (k a s)⁻¹ = v 4 * v 3 * (v 2)⁻¹ * (v 1)⁻¹ := by unfold k v; group
  rw [e]

private theorem leftPiece :
    MulAut.conj (a^(2:ℤ))⁻¹ ((k a s)⁻¹ * c) =
    v 0 * v 4 * (v 2)⁻¹ * v 4 * (v 1)⁻¹ *
    (v 3 * v 4 * (v 0)⁻¹ * (v 1)⁻¹) := by
  rw [c1]
  have v5 : v 5 = v 0 := u_period cover 0
  have v6 : v 6 = v 1 := u_period cover 1
  unfold g k
  simp only [map_mul (MulAut.conj (a^(2:ℤ))⁻¹),map_inv (MulAut.conj (a^(2:ℤ))⁻¹),v,
    Pentagon.shift,show (3:ℤ)+2=5 by rfl,show (4:ℤ)+2=6 by rfl]
  dsimp only [v] at v5 v6
  rw [v5,v6]
  rfl

private theorem rightPiece :
    MulAut.conj (a^(3:ℤ))⁻¹ (k a s * c) =
    v 0 * v 1 * (v 3)⁻¹ * v 1 * (v 4)⁻¹ *
    (v 2 * v 1 * (v 0)⁻¹ * (v 4)⁻¹) := by
  rw [c2]
  have v5 : v 5 = v 0 := u_period cover 0
  have v6 : v 6 = v 1 := u_period cover 1
  have v7 : v 7 = v 2 := u_period cover 2
  simp only [map_mul (MulAut.conj (a^(3:ℤ))⁻¹),map_inv (MulAut.conj (a^(3:ℤ))⁻¹),
    rot,show (2:ℤ)+3=5 by rfl,show (3:ℤ)+3=6 by rfl,show (4:ℤ)+3=7 by rfl,v5,v6,v7]
  rfl

private theorem collapse (A B C D E : G) (ab : Commute A B) (bc : Commute B C)
    (de : Commute D E) (ea : Commute E A) :
    (A*E*C⁻¹*E*B⁻¹*(D*E*A⁻¹*B⁻¹)) * (A*B*D⁻¹*B*E⁻¹*(C*B*A⁻¹*E⁻¹)) =
    MulAut.conj (A*E*C⁻¹) (E*B⁻¹*E*B*E⁻¹*B) := by
  have P : A⁻¹*B⁻¹*A*B = 1 := by rw [ab.inv_left.inv_right.eq]; group
  have Q : D*E*D⁻¹ = E := by rw [de.eq,mul_inv_cancel_right]
  calc _ = A*E*C⁻¹*E*B⁻¹*D*E*(A⁻¹*B⁻¹*A*B)*D⁻¹*B*E⁻¹*(C*B)*(A⁻¹*E⁻¹) := by group
       _ = A*E*C⁻¹*E*B⁻¹*(D*E*D⁻¹)*B*E⁻¹*(C*B)*(A⁻¹*E⁻¹) := by rw [P]; group
       _ = _ := by rw [Q,←bc.eq,ea.symm.inv_left.inv_right.eq,MulAut.conj_apply]; group

private theorem rotatePair (x A B : G) (hx : x^5 = 1) :
    MulAut.conj (x^2) (x * A * (x⁻¹ * B)) =
     MulAut.conj (x^(2:ℤ))⁻¹ A * MulAut.conj (x^(3:ℤ))⁻¹ B := by
  have h : x^3 = (x^2)⁻¹ := by rw [eq_inv_iff_mul_eq_one,← pow_add,hx]
  simp only [show (2:ℤ) = ↑(2:ℕ) by rfl,show (3:ℤ) = ↑(3:ℕ) by rfl,
    zpow_natCast,MulAut.conj_apply,inv_inv]
  rw [h]
  calc _ = (x^2*x)*A*x⁻¹*B*(x^2)⁻¹ := by group
       _ = _ := by
          have t : x⁻¹ = x^2*x^2 := by rw [←pow_add]; exact (Commuting.fourth hx).symm
          rw [←pow_succ,h,t]; group

theorem orbit_conj :
    ∃ d : S, ((a * (k a s)⁻¹ * c) * (a⁻¹ * (k a s) * c)) =
      d * (u a s 4 * (u a s 1)⁻¹ * u a s 4 * u a s 1 * (u a s 4)⁻¹ * u a s 1) * d⁻¹ := by
  have ea : Commute (v 4) (v 0) := by
    have e : Commute (v 4) (v 5) := adjacent cover.toShear 4
    rw [show v 5 = v 0 from u_period cover 0] at e
    exact e
  have ab : Commute (v 0) (v 1) := adjacent cover.toShear 0
  refine ⟨(a^2)⁻¹ * (v 0 * v 4 * (v 2)⁻¹), ?_⟩
  apply (MulAut.conj (a^2)).injective
  rw [mul_assoc a, mul_assoc a⁻¹,rotatePair a _ _ (cover.ker a cover.proj_a),
    leftPiece,rightPiece,collapse (v 0) (v 1) (v 2) (v 3) (v 4) ab (adjacent cover.toShear 1)
      (adjacent cover.toShear 3) ea]
  unfold v
  simp only [MulAut.conj_apply,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one]

theorem orbit_cancel : ((a * (k a s)⁻¹ * c) * (a⁻¹ * (k a s) * c)) ^ 5 = 1 := by
  have ea : Commute (v 4) (v 0) := by
    have e : Commute (v 4) (v 5) := adjacent cover.toShear 4
    rw [show v 5 = v 0 from u_period cover 0] at e
    exact e
  have ab : Commute (v 0) (v 1) := adjacent cover.toShear 0
  have P : (v 4 * (v 1)⁻¹ * v 4 * v 1 * (v 4)⁻¹ * v 1)^5 = 1 := by
    have Q := ab.symm
    apply centralizer_five proj cover.ker (u_torsion cover.toShear 0) _
      (((((ea.mul_left Q.inv_left).mul_left ea).mul_left Q).mul_left ea.inv_left).mul_left Q)
    rw [proj_u cover]; exact cover.cyclic
  obtain ⟨d,e⟩ := orbit_conj
  rw [e,←MulAut.conj_apply,←map_pow]
  unfold v at P
  rw [P,map_one]

#print axioms orbit_conj
#print axioms orbit_cancel
end Pentagon.Period
