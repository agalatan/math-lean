import J2Product

namespace Burnside5.Burnside.J2Orbit
open Free
set_option maxHeartbeats 1500000

/-- A shear followed by an inner automorphism. -/
def shift : MulAut B :=
  (subst (y⁻¹*x*y⁻¹) y).toMulEquiv (subst (y*x*y) y)
    (by apply hom_ext <;> simp [subst, mul_assoc])
    (by apply hom_ext <;> simp [subst, mul_assoc])

theorem shift_x : shift x = y⁻¹*x*y⁻¹ := lift_x five (y⁻¹*x*y⁻¹) y
theorem shift_y : shift y = y := lift_y five (y⁻¹*x*y⁻¹) y

theorem shift_five : shift^5 = 1 := by
  have e : (shift^5).toMonoidHom = (1 : MulAut B).toMonoidHom := by
    apply hom_ext
    · change (shift^5) x = x
      simp only [pow_succ, pow_zero, MulAut.one_apply, MulAut.mul_apply, map_mul, shift_x,
        shift_y, map_inv]
      calc
        _ = (y^5)⁻¹ * x * (y^5)⁻¹ := by group
        _ = x := by rw [five]; group
    · change (shift^5) y = y
      simp only [pow_succ, pow_zero, MulAut.one_apply, MulAut.mul_apply, shift_y]
  ext g
  exact DFunLike.congr_fun e g

theorem shift_term (i : ℕ) : shift (term x y i) = term x y (i+1) := by
  have e : y^3 = (y^2)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_add]
    exact five y
  simp only [term, map_mul, map_inv, map_pow, shift_x, shift_y, e]
  group

theorem orbit (i : ℕ) : (shift^i) (term x y 0) = term x y i := by
  induction i with
  | zero => rw [pow_zero, MulAut.one_apply]
  | succ i ih => rw [pow_succ', MulAut.mul_apply, ih, shift_term]

/-- The order-five action producing these terms is outer. -/
theorem outer (f : B) (h : ∀ g, shift g = f*g*f⁻¹) : False := by
  have step (i : ℕ) : f * term x y i = term x y (i+1) * f := by
    rw [← shift_term, h]
    group
  exact noShift f (step 0) (step 1)

def norm (u : B) := u * shift u * (shift^2) u * (shift^3) u * (shift^4) u

theorem norm_eq : norm (term x y 0) = J1Half.eval x y ImageComm.J2 := by
  rw [norm, shift_term, orbit, orbit, orbit]
  exact product x y (five y)

#print axioms shift_five
#print axioms orbit
#print axioms outer
#print axioms norm_eq
end Burnside5.Burnside.J2Orbit
