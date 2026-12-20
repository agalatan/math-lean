-- codex-2f29
import Conditional
import Single

/-! Relate the six pair tests and the further twenty-four free-pair tests
to the explicit 75-letter word. There is no HWW enumeration hypothesis here. -/
namespace Burnside5.Burnside.Shlepkin

/-- At least one of the thirty marked equations holds on the free pair. -/
def someMarked : Prop :=
  holds Free.x Free.y "01100110100101101001011010011001" "10011001011010010110100101100110" ∨
  holds Free.x Free.y "0101101001010110011001010110100101" "1010010110101001100110101001011010" ∨
  holds Free.x Free.y "010101101001011010100110011010100101" "101001010110011001010110100101101010" ∨
  holds Free.x Free.y "010110101001100110101001011010010101" "101010010110100101011001100101011010" ∨
  holds Free.x Free.y "011001101010010110100101011010100101" "101001010110101001011010010101100110" ∨
  holds Free.x Free.y "010110101001010110100101101010011001" "100110010101101001011010100101011010" ∨
  PairLaw.NewRows

theorem someMarked_iff : someMarked ↔ Finite Free.B := by
  simp only [someMarked, ← free_row27, ← free_row266, ← free_row1822,
    ← free_row1823, ← free_row1857, ← free_row1896, PairLaw.any_new, or_self]

/-- Survival of the single positive word is exactly simultaneous failure
of the thirty tests. This does not classify row 1 or J₂. -/
theorem survives_iff_none :
    Positive.value Free.x Free.y Positive.single75.toList ≠ 1 ↔ ¬someMarked := by
  rw [← Positive.single_infinite, someMarked_iff, not_finite_iff_infinite]

#print axioms someMarked_iff
#print axioms survives_iff_none
end Burnside5.Burnside.Shlepkin
