import Codes

namespace Burnside5.Burnside.J2Grid

theorem rigidity (p q r s : Idx)
    (h : let P := cell Free.x Free.y
         P 0 * P p * P q * P r * P s = 1) : good p q r s = true := by
  have e := congrArg color (admissible h)
  rw [lcheck, rcheck, leftTag, rightTag] at e
  split at e <;> split at e
  · rename_i h₁ h₂
    have ee : progression 2 r = p := Fin.ext e.symm
    rw [ee] at h₂
    change ((legal p && q == progression 2 p) && r == progression 3 p && s == progression 4 p) = true
    simp only [Bool.and_eq_true] at h₁ h₂ ⊢
    exact ⟨⟨h₁,h₂.1.2⟩,h₂.2⟩
  · omega
  · have := (progression 2 r).isLt
    omega
  · omega

#print axioms rigidity
end Burnside5.Burnside.J2Grid
