-- codex-2f29. Interpolation over the 25 element grid with module coefficients.
import Extract

namespace Burnside5.Burnside.Grid
open Finset
variable {M : Type*} [AddCommGroup M] [Module K M]

private def low (i : I) (z : K) : K :=
  if i = 0 then 1 - z^4 else -(z^(4 - i.val))

private theorem moment : ∀ i j : I,
    s5 (fun a => low i a * a^j.val) = if j = i then 1 else 0 := by decide +kernel

/-- Writing the polynomial as a low part and its two high coefficients,
the grid hypotheses imply that it vanishes formally over arbitrary extensions. -/
theorem interpolate (A : T → M) (B : P → M) (C : I → M)
    (grid : ∀ a b : K, (∑ z, left a b z • A z) = ∑ z, right a b z • B z)
    (line : ∀ a : K,
      (∑ i : I, (a^i.val) • C i) +
      (a^5) • (∑ z, high false z.1 z.2.1 z.2.2 • A z) +
      (a^6) • (∑ z, high true z.1 z.2.1 z.2.2 • A z) = 0) :
    (∀ i, C i = 0) ∧ (∀ s, (∑ z, high s z.1 z.2.1 z.2.2 • A z) = 0) := by
  refine ⟨?_,extract A B grid⟩
  simp only [extract A B grid,smul_zero,add_zero] at line
  intro i
  have sm (f : K → K) : (∑ j : I, f j.val) = s5 f := by
    simp [I,s5,Fin.sum_univ_succ,add_assoc]
    rfl
  have e : (∑ j : I, low i j.val • ∑ d : I, ((j.val : K)^d.val) • C d) = 0 := by
    simp only [line,smul_zero,sum_const_zero]
  simp only [smul_sum,smul_smul] at e
  rw [sum_comm] at e
  have m (d : I) : (∑ j : I, low i j.val * (j.val : K)^d.val) =
      if d = i then 1 else 0 :=
    (sm (fun a => low i a * a^d.val)).trans (moment i d)
  simpa only [← sum_smul,m,ite_smul,zero_smul,one_smul,sum_ite_eq',mem_univ,ite_true] using e

#print axioms interpolate
end Burnside5.Burnside.Grid
