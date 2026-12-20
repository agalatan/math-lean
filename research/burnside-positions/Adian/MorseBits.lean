-- codex-2f29
import Morse
import MorseFree

/-! The finite substitution words are nested prefixes of the overlap-free sequence. -/

namespace Burnside5.Burnside.Morse

private theorem expand_bits (k : ℕ) :
    expand ((List.range k).map bit) = (List.range (2 * k)).map bit := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, show 2 * (k + 1) = (2 * k).succ.succ by omega,
        List.range_succ, List.range_succ, List.map_append, List.map_append]
    unfold expand at *
    rw [List.flatMap_append, ih]
    simp [bit_even, bit_odd, List.append_assoc]

/-- At stage n, substitution gives the first 2^n letters of the parity sequence. -/
theorem word_bits (n : ℕ) : word n = (List.range (2 ^ n)).map bit := by
  induction n with
  | zero =>
    change [false] = [bit 0]
    rw [bit_zero]
  | succ n ih =>
    change expand (word n) = _
    rw [ih, expand_bits, Nat.pow_succ, Nat.mul_comm]

theorem word_length (n : ℕ) : (word n).length = 2 ^ n := by
  simp [word_bits]

theorem word_bit (n i : ℕ) (hi : i < (word n).length) : (word n)[i] = bit i := by
  simp [word_bits]

theorem word_prefix {m n : ℕ} (h : m ≤ n) : List.IsPrefix (word m) (word n) := by
  have hp : 2 ^ m ≤ (2 : ℕ) ^ n := Nat.pow_le_pow_right (by decide) h
  rw [word_bits, word_bits]
  apply List.IsPrefix.map
  simpa only [List.take_range, Nat.min_eq_left hp] using
    List.take_prefix (2 ^ m) (List.range (2 ^ n))

/-- No positive-period overlap fits anywhere in a finite substitution word. -/
theorem word_no_overlap (n i p : ℕ) (hp : 0 < p) (h : i + 2 * p < (word n).length) :
    ¬ ∀ (j : ℕ) (_ : j ≤ p),
      (word n)[i + j]'(by omega) = (word n)[i + p + j]'(by omega) := by
  intro e
  apply no_overlap i p hp
  intro j hj
  simpa only [word_bit] using e j hj

private theorem bit_at (n : ℕ) (u v w : List Bool) (e : u ++ (v ++ w) = word n)
    (j : ℕ) (hj : j < v.length) : bit (u.length + j) = v[j] := by
  have hl : u.length + j < (word n).length := by
    rw [← e, List.length_append, List.length_append]
    omega
  rw [← word_bit n _ hl]
  simp only [← e, List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem_append_left hj]

/-- In word notation, the factor X X x is forbidden whenever x is the first letter of X. -/
theorem word_no_overlap_infix (n : ℕ) (x : Bool) (v : List Bool) :
    ¬ List.IsInfix ((x :: v) ++ (x :: v) ++ [x]) (word n) := by
  rintro ⟨u, w, h⟩
  let t := x :: v
  have left : u ++ ((t ++ [x]) ++ (v ++ [x] ++ w)) = word n := by
    simpa only [t, List.append_assoc, List.cons_append, List.nil_append] using h
  have right : (u ++ t) ++ ((t ++ [x]) ++ w) = word n := by
    simpa only [t, List.append_assoc, List.cons_append, List.nil_append] using h
  apply no_overlap u.length t.length (Nat.zero_lt_succ v.length)
  intro j hj
  have hl : j < (t ++ [x]).length := by rw [List.length_append]; exact Nat.lt_succ_of_le hj
  rw [bit_at _ _ _ _ left j hl, ← List.length_append, bit_at _ _ _ _ right j hl]

/-- No finite substitution word contains three consecutive copies of a nonempty word. -/
theorem word_cube_free (n : ℕ) (t : List Bool) (ht : t ≠ []) :
    ¬ List.IsInfix (t ++ t ++ t) (word n) := by
  cases t with
  | nil => exact False.elim (ht rfl)
  | cons x v =>
    intro h
    apply word_no_overlap_infix n x v
    refine List.IsInfix.trans (List.IsPrefix.isInfix ?_) h
    exact ⟨v, by simp only [List.append_assoc, List.cons_append, List.nil_append]⟩

#print axioms word_bits
#print axioms word_length
#print axioms word_bit
#print axioms word_prefix
#print axioms word_no_overlap
#print axioms word_no_overlap_infix
#print axioms word_cube_free

end Burnside5.Burnside.Morse
