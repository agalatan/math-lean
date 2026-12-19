-- Burnside5/Directions/Masks.lean
import Std

/-! Masks for evaluating every binary word of a fixed length in parallel.
    Bit i records the word whose binary digits spell i, most significant first.
    Passing from n to n+1 doubles each column, prepending a separator column. -/
namespace Burnside.Masks

def ones (n : Nat) : Nat := 2 ^ (2 ^ n) - 1

private def twice (n m : Nat) : Nat :=
  (m &&& ones n) ||| (m <<< (2 ^ n))

private def duplicate (n : Nat) (p : Nat × Nat) : Nat × Nat :=
  (twice n p.1, twice n p.2)

def letters : Nat → List (Nat × Nat)
  | 0 => []
  | n+1 => (ones n, ones n <<< (2 ^ n)) :: (letters n).map (duplicate n)

def Match (i : Nat) : List (Nat × Nat) → List Bool → Prop
  | [], [] => True
  | p :: ps, b :: bs => (p.1.testBit i = (!b) ∧ p.2.testBit i = b) ∧ Match i ps bs
  | _, _ => False

theorem len (n : Nat) : (letters n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [letters, ih]

theorem concat {i : Nat} {ps qs : List (Nat × Nat)} {w v : List Bool}
    (a : Match i ps w) (b : Match i qs v) : Match i (ps ++ qs) (w ++ v) := by
  induction ps generalizing w with
  | nil => cases w with
    | nil => exact b
    | cons => exact False.elim a
  | cons p ps ih => cases w with
    | nil => exact False.elim a
    | cons c w =>
      simp only [List.cons_append, Match] at a ⊢
      exact ⟨a.1, ih a.2⟩

theorem copies {i : Nat} {ps : List (Nat × Nat)} {w : List Bool} (k : Nat)
    (a : Match i ps w) :
    Match i (List.replicate k ps).flatten (List.replicate k w).flatten := by
  induction k with
  | zero => exact True.intro
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons]
    exact concat a ih

theorem ones_bit (n i : Nat) : (ones n).testBit i = true ↔ i < 2 ^ n := by
  simp [ones, Nat.testBit_two_pow_sub_one]

private theorem twice_bit {n i : Nat} (h : i < 2^n) (m : Nat) (b : Bool) :
    (twice n m).testBit (if b then i + 2^n else i) = m.testBit i := by
  cases b
  · simp [twice, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
      (ones_bit n i).mpr h, Nat.not_le.mpr h]
  · have hn : (ones n).testBit (i + 2^n) = false := by
      simp [ones, Nat.testBit_two_pow_sub_one]
    simp [twice, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, hn]

private theorem match_twice {i n : Nat} {ps : List (Nat × Nat)} {w : List Bool}
    (h : i < 2^n) (b : Bool) (a : Match i ps w) :
    Match (if b then i + 2^n else i) (ps.map (duplicate n)) w := by
  induction ps generalizing w with
  | nil => cases w <;> exact a
  | cons p ps ih => cases w with
    | nil => exact False.elim a
    | cons c w =>
      simp only [Match] at a
      simp only [List.map_cons, Match, duplicate, twice_bit h]
      exact ⟨a.1, ih a.2⟩

theorem covers (w : List Bool) :
    ∃ i : Nat, (ones w.length).testBit i = true ∧ Match i (letters w.length) w := by
  induction w with
  | nil => exact ⟨0, by decide, True.intro⟩
  | cons b w ih =>
    obtain ⟨i,hi,hw⟩ := ih
    have h := (ones_bit w.length i).mp hi
    refine ⟨if b then i + 2^w.length else i, ?_, ?_⟩
    · rw [ones_bit, List.length_cons, Nat.pow_succ]
      split <;> omega
    · rw [List.length_cons, letters, Match]
      refine ⟨?_,match_twice h b hw⟩
      cases b
      · simp [hi, Nat.testBit_shiftLeft, Nat.not_le.mpr h]
      · have hn : (ones w.length).testBit (i + 2^w.length) = false := by
          simp [ones, Nat.testBit_two_pow_sub_one]
        simp [hn, Nat.testBit_shiftLeft, hi]
end Burnside.Masks
#print axioms Burnside.Masks.covers
#print axioms Burnside.Masks.copies
