-- codex-2f29. Class two in the finite image of the second Engel pair.
import Grade

namespace Burnside5.Burnside.Grade
open Free

private def word : PC.W := PC.entry 6 4

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16384 in
private theorem products :
    PC.entry 2 1 = [3] ∧ PC.entry 3 1 = [4] ∧ PC.entry 4 1 = [6] ∧
    PC.pcMul word [4] = 4 :: word ∧ PC.pcMul word [6] = 6 :: word := by
  decide +kernel

-- Finiteness of B is precisely the hypothesis being tested.
set_option linter.concreteInstances false in
theorem pc (step : PC.Step) [Finite B] :
    Commute (cm U T) U ∧ Commute (cm U T) T := by
  obtain ⟨g,ey,ex,_,_,m⟩ := PC.Good.of_finite step B five y x
  obtain ⟨a,b,c,d,e⟩ := products
  have one (i) : PC.value g [i] = g i := by simp [PC.value]
  have s1 := m 2 1 (by decide)
  have s2 := m 3 1 (by decide)
  have s3 := m 4 1 (by decide)
  rw [a,one] at s1
  rw [b,one] at s2
  rw [c,one] at s3
  have s4 : cm (g 6) (g 4) = PC.value g word := m 6 4 (by decide)
  have eu : U = g 4 := by simp only [U,Engel.seq,← ex,← ey,s1,s2]
  have et : T = g 4 * g 6 := by
    rw [T,eu,← ey,← s3,cm,mul_inv_cancel_left]
  have ec : cm U T = (PC.value g word)⁻¹ := by
    rw [eu,et,← s4]
    unfold cm cj
    group
  have single (i) (eq : PC.pcMul word [i] = i :: word) :
      Commute (PC.value g word)⁻¹ (g i) := by
    have he := congrArg (PC.value g) eq
    rw [PC.vcons,PC.pcMul_ok five m,one] at he
    exact (show Commute _ _ from he).inv_left
  rw [ec,eu,et]
  exact ⟨single _ d,(single _ d).mul_right (single _ e)⟩

#print axioms pc
end Burnside5.Burnside.Grade
