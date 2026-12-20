-- codex-2f29
import Burnside5.Core.EngelCriterion

/-! Overlap-freeness of the binary Thue–Morse sequence by descent on the period. -/

namespace Burnside5.Burnside.Morse

/-- The parity of the number of ones in the binary expansion of the index. -/
def bit (n : ℕ) : Bool :=
  if n = 0 then false else if n % 2 = 0 then bit (n / 2) else !(bit (n / 2))
termination_by n
decreasing_by all_goals omega

theorem bit_zero : bit 0 = false := by
  rw [bit, ite_eq_left rfl]

theorem bit_even (i : ℕ) : bit (2 * i) = bit i := by
  by_cases hi : i = 0
  · subst i
    rfl
  rw [bit, ite_eq_right (by omega), ite_eq_left (by omega), show 2 * i / 2 = i by omega]

theorem bit_odd (i : ℕ) : bit (2 * i + 1) = !(bit i) := by
  rw [bit, ite_eq_right (by omega), ite_eq_right (by omega), show (2 * i + 1) / 2 = i by omega]

private theorem flip (k : ℕ) (hk : k % 2 = 0) : bit (k + 1) = !(bit k) := by
  obtain ⟨i, rfl⟩ : ∃ i, k = 2 * i := ⟨k / 2, by omega⟩
  rw [bit_even, bit_odd]

-- At odd distance one of each pair of corresponding edges begins at an even index.
private theorem odd_period (i p : ℕ) (hp : p % 2 = 1)
    (h : ∀ j ≤ p, bit (i + j) = bit (i + p + j)) : False := by
  have step (j : ℕ) (hj : j < p) : bit (i + (j + 1)) = !(bit (i + j)) := by
    by_cases he : (i + j) % 2 = 0
    · exact flip (i + j) he
    rw [h (j + 1) hj, h j (by omega)]
    exact flip (i + p + j) (by omega)
  have parity (j : ℕ) (hj : j ≤ p) :
      bit (i + j) = if j % 2 = 0 then bit i else !(bit i) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [step j hj, ih (by omega)]
      by_cases he : j % 2 = 0
      · rw [ite_eq_left he, ite_eq_right (by omega)]
      · rw [ite_eq_right he, ite_eq_left (by omega), Bool.not_not]
  have e : bit i = bit (i + p) := h 0 (by omega)
  rw [parity p (Nat.le_refl p), ite_eq_right (by omega)] at e
  cases hbit : bit i <;> simp [hbit] at e

/-- No factor of length 2p + 1 has positive period p. -/
theorem no_overlap (i p : ℕ) (hp : 0 < p) :
    ¬ ∀ j ≤ p, bit (i + j) = bit (i + p + j) := by
  induction p using Nat.strongRecOn generalizing i with
  | ind p ih =>
    intro h
    by_cases he : p % 2 = 0
    · -- For an even period, read every second letter and halve the period.
      apply ih (p / 2) (by omega) (i / 2) (by omega)
      intro j hj
      have e := h (2 * j) (by omega)
      by_cases hi : i % 2 = 0
      · rw [show i + 2 * j = 2 * (i / 2 + j) by omega,
            show i + p + 2 * j = 2 * (i / 2 + p / 2 + j) by omega, bit_even, bit_even] at e
        exact e
      · rw [show i + 2 * j = 2 * (i / 2 + j) + 1 by omega,
            show i + p + 2 * j = 2 * (i / 2 + p / 2 + j) + 1 by omega, bit_odd, bit_odd] at e
        simpa using e
    · exact odd_period i p (by omega) h

#print axioms bit_zero
#print axioms bit_even
#print axioms bit_odd
#print axioms no_overlap

end Burnside5.Burnside.Morse
