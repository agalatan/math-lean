-- burnside-5/Burnside5/Core/BackwardsFour.lean
import Burnside5.Core.Base

namespace Burnside5

/-! Four consecutive forward letters cannot multiply to one in a
nontrivial reverse commutator orbit. -/
namespace Burnside.Backwards
variable {G : Type*} [Group G]

theorem fibonacci_inner (h : Five G) (b c u : G)
    (p : cj b u = c) (q : cj c u = c*b) : cm b c = 1 := by
  let T (g : G) := cj g u
  have P : T b = c := p
  have Q : T c = c*b := q
  have per (g : G) : T (T (T (T (T g)))) = g := by
    calc
      _ = cj g (u^5) := by unfold T cj; simp only [pow_succ,pow_zero]; group
      _ = g := by rw [h]; simp [cj]
  have inv (g : G) : T g⁻¹ = (T g)⁻¹ := by unfold T cj; group
  have flip : T (cm b c) = (cm b c)⁻¹ := by
    calc
      _ = cm (T b) (T c) := by unfold T cm cj; group
      _ = _ := by rw [P,Q]; unfold cm cj; group
  have two : T (T (cm b c)) = cm b c := by rw [flip,inv,flip,inv_inv]
  have f : (cm b c)⁻¹ = cm b c := by
    have e := per (cm b c)
    rw [two,two,flip] at e
    exact e
  have sq : cm b c * cm b c = 1 := by
    calc
      _ = (cm b c)⁻¹ * cm b c := congrArg (fun w => w * cm b c) f.symm
      _ = 1 := inv_mul_cancel _
  calc
    _ = (cm b c * cm b c)^2 * cm b c := by rw [sq,one_pow,one_mul]
    _ = (cm b c)^5 := by simp only [pow_succ,pow_zero,one_mul,mul_assoc]
    _ = 1 := h _

theorem four_collapse (h : Five G) (b c d e : G)
    (x : b = cm c d) (y : c = cm d e) (z : b*c*d*e = 1) : cm b c = 1 := by
  have E : e = (b*c*d)⁻¹ := eq_inv_of_mul_eq_one_right z
  have p : cj b (c*d) = c := by
    have m : b*c*d = d*c*b*c := by
      calc
        _ = d * cm d e * b * c := by rw [E]; unfold cm cj; group
        _ = _ := by rw [← y]
    calc
      _ = (c*d)⁻¹ * (b*c*d) := by unfold cj; group
      _ = _ := by rw [m,x]; unfold cm cj; group
  have q : cj c (c*d) = c*b := by rw [x]; unfold cm cj; group
  exact fibonacci_inner h b c (c*d) p q

end Burnside.Backwards

end Burnside5
