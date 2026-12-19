-- Burnside5/Pentagon/Coefficient.lean
import Burnside5.Pentagon.PalAction

/-! The coefficient of c = g h² and its norm under right conjugation by c. -/
namespace Pentagon.Primitive
open Realization Commuting
set_option maxRecDepth 8192

def stepCoeff := transport (marked^2 * coeff x y)

theorem stepCoeff_eq : incl (transport⁻¹ stepCoeff) = c*s⁻¹ := by
  rw [stepCoeff,←MulAut.mul_apply,inv_mul_cancel,MulAut.one_apply,map_mul,map_pow,
    marked_eq,c,(signed_pair.pow_right 2).eq,g_form',mul_assoc,mul_inv_cancel_right]

private theorem norm_expand {G : Type*} [Group G] (v t : G) :
    v * (t⁻¹ * v * t) * ((t^2)⁻¹ * v * t^2) * ((t^3)⁻¹ * v * t^3) *
      ((t^4)⁻¹ * v * t^4) = (v*t⁻¹)^5 * t^5 := by
  simp only [pow_succ,pow_zero,one_mul]
  group

theorem stepNorm :
    let v := incl (transport⁻¹ stepCoeff)
    v * (c⁻¹ * v * c) * ((c^2)⁻¹ * v * c^2) * ((c^3)⁻¹ * v * c^3) *
      ((c^4)⁻¹ * v * c^4) = incl W := by
  dsimp only
  rw [norm_expand,stepCoeff_eq,←MulAut.conj_apply,←map_pow,inv_pow,cover.torsion,
      inv_one,map_one,one_mul,c_five]

#print axioms stepCoeff_eq
#print axioms stepNorm
end Pentagon.Primitive
