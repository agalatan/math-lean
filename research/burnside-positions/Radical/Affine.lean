-- codex-2f29. One prescribed affine coefficient gives the Lie derivative.
import Mathlib.Algebra.CharP.Defs
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

namespace Burnside5.Burnside.Affine

variable {R : Type*} [Ring R]

def V (h : R) := h+h-1
def Q (h : R) := 1+h+h-h^2-h^3-h^3+h^4
def N (h : R) := 1+h+h^2+h^3+h^4

private theorem five [CharP R 5] (x : R) : 5 • x = 0 := by
  rw [nsmul_eq_mul,CharP.cast_eq_zero R 5,zero_mul]

theorem inverse [CharP R 5] (h : R) (h5 : h^5 = 1) :
    V h * Q h = 1 ∧ Q h * V h = 1 := by
  have a : V h * Q h = 2 • h^5 - 1 + 5 • (h^2-h^4) := by
    unfold V Q
    noncomm_ring
  have b : Q h * V h = V h * Q h := by unfold V Q; noncomm_ring
  rw [b,a,h5,five,two_nsmul,add_zero,add_sub_cancel_right]
  exact ⟨rfl,rfl⟩

private theorem expand [CharP R 5] (h i j l T : R) :
    h*T-T*h = T - 2 • (h*T*l) + 2 • (j*T*i)
      - 2 • ((h+h-1)*T*(1+h+h-i-j-j+l) +
        (1+1-j)*T*(1-h+i-j-j+l+l) + (j+j-h)*T*(-1-1+h+h+i-j+l))
      - (h-1)*T*(1+h+i+j+l) := by
  let z := T*(h+h-i+j-l) + h*T*(-1-1-h+i+j-l) + j*T*(1+1-h-h)
  have aux : h*T-T*h + 5 • z = T - 2 • (h*T*l) + 2 • (j*T*i)
      - 2 • ((h+h-1)*T*(1+h+h-i-j-j+l) +
        (1+1-j)*T*(1-h+i-j-j+l+l) + (j+j-h)*T*(-1-1+h+h+i-j+l))
      - (h-1)*T*(1+h+i+j+l) := by
    unfold z
    simp only [add_mul,sub_mul,mul_add,mul_sub,one_mul,mul_one,mul_neg,mul_assoc]
    abel
  rwa [five,add_zero] at aux

/-- Adjoint actions by group elements and by the single type of unit
V(h) = 2h - 1 suffice, up to the displayed norm error. -/
theorem derivative [CharP R 5] (h T : R) (h5 : h^5 = 1) :
    h*T-T*h = T - 2 • (h*T*h^4) + 2 • (h^3*T*h^2)
      - 2 • (V h*T*Q h + (h^3*V (h^2))*T*(Q (h^2)*h^2)
        + (h*V (h^2))*T*(Q (h^2)*h^4))
      - (h-1)*T*N h := by
  have reduce (n : ℕ) : h^(5+n) = h^n := by rw [pow_add,h5,one_mul]
  have e : h^3*V (h^2) = 1+1-h^3 := by
    unfold V
    rw [mul_sub,mul_add,mul_one,← pow_add,h5]
  have f : h*V (h^2) = h^3+h^3-h := by
    unfold V
    noncomm_ring
  have a : Q (h^2)*h^2 = 1-h+h^2-h^3-h^3+h^4+h^4 := by
    simp only [Q,add_mul,sub_mul,one_mul,← pow_mul,← pow_add]
    change h^2+h^4+h^4-h^(5+1)-h^(5+3)-h^(5+3)+h^(5+5) = _
    rw [reduce,reduce,reduce,pow_one,h5]
    abel
  have b : Q (h^2)*h^4 = -1-1+h+h+h^2-h^3+h^4 := by
    simp only [Q,add_mul,sub_mul,one_mul,← pow_mul,← pow_add]
    change h^4+h^(5+1)+h^(5+1)-h^(5+3)-h^(5+5)-h^(5+5)+h^(5+7) = _
    rw [reduce,reduce,reduce,reduce,pow_one,h5,show h^7=h^2 from reduce 2]
    abel
  rw [e,f,a,b]
  exact expand h (h^2) (h^3) (h^4) T

#print axioms inverse
#print axioms derivative

end Burnside5.Burnside.Affine
