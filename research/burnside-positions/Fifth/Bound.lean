-- codex-2f29. Telescoping the fifth-power trace.
import PowerTrace

namespace Fifth
variable {E A : Type*} [Group E] [AddCommGroup A]

variable (q : Trace E A)

theorem firstSum (x a : E) :
    5 • Y q x (x⁻¹^3*a) + 5 • Y q x (x⁻¹^2*a) + 5 • Y q x (x⁻¹*a) +
      5 • Y q x a + 5 • Y q x (x*a) = 0 := by
  rw [← Pstep,← Pstep,← Pstep,← Pstep,← Pstep,
    show x*(x⁻¹^3*a) = x⁻¹^2*a by group,
    show x*(x⁻¹^2*a) = x⁻¹*a by group,mul_inv_cancel_left,
    show x*(x*a) = x^5*(x⁻¹^3*a) by rw [← mul_assoc,← sq]; group,Pperiod]
  abel

def flux (x a : E) := Y q x a + Y q (a*x) a + Y q (a*x) ((a*x)*a)

theorem fluxDelta (x a : E) :
    5 • Y q x (x⁻¹*a) = 5 • flux q x a - 5 • flux q (a*x) a := by
  have h := firstSum q (a*(a*x)) a
  rw [Ypair1,← mul_assoc a a x,← sq a,Ypair0,
    show a^2*x = a*(a*x) by rw [sq,mul_assoc],Ymiddle,Ymiddle] at h
  unfold flux
  linear_combination (norm := abel) h

theorem fluxPeriod (x a : E) : flux q (a^5*x) a = flux q x a := by
  unfold flux
  rw [← mul_assoc a (a^5),← (q.central a a).eq,mul_assoc,
    Yperiod,Yperiod,Yperiod,mul_assoc (a^5),Ysymm q (a*x) (a^5*_),
    Yperiod,Ysymm q (a*x*a)]

theorem killConjugates (x a : E) : 25 • Y q x (x⁻¹*a) = 0 := by
  have h := fluxDelta q x a
  have i := fluxDelta q (a*x) a
  have j := fluxDelta q (a*(a*x)) a
  have k := fluxDelta q (a*(a*(a*x))) a
  have l := fluxDelta q (a*(a*(a*(a*x)))) a
  simp only [Ymiddle] at i j k l
  rw [show a*(a*(a*(a*(a*x)))) = a^5*x by simp only [pow_succ,pow_zero,one_mul,mul_assoc],
      fluxPeriod] at l
  linear_combination (norm := abel) h+i+j+k+l

theorem killY (x a : E) : 25 • Y q x a = 0 := by
  simpa only [inv_mul_cancel_left] using killConjugates q x (x*a)

theorem fourth (x a : E) :
    q.t ((x^2)^2*(a^2)^2) = 5 • q.t x + 5 • q.t a - q.t (x*a) := by
  rw [show (x^2)^2*(a^2)^2 = x^5*(x⁻¹*(a^5*a⁻¹)) by group,
    ← mul_assoc x⁻¹,← (q.central a x⁻¹).eq,mul_assoc (a^5),
    q.shift,q.shift,rotinv]
  abel

theorem bound (x a : E) :
    125 • (q.t (x*a) - q.t x - q.t a) = 0 := by
  have h := killY q x a
  have k := killY q (x^2) (a^2)
  unfold Y at h k
  rw [fourth] at k
  linear_combination (norm := abel) -k-h-h

#print axioms firstSum
#print axioms fluxDelta
#print axioms fluxPeriod
#print axioms killConjugates
#print axioms killY
#print axioms fourth
#print axioms bound
end Fifth
