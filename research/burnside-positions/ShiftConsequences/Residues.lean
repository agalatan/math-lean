-- codex-2f29. Simultaneous scaling normalizes three indices to 1,2,3.
import Mathlib.Algebra.Group.Fin.Basic

namespace ThreeShifts
abbrev Z := Fin 5
def available3 (b c x : Z) : Prop := x = 0 ∨ x = b ∨ x = c
def available4 (b c d x : Z) : Prop := available3 b c x ∨ x = d

instance (b c x : Z) : Decidable (available3 b c x) := by unfold available3; infer_instance
instance (b c d x : Z) : Decidable (available4 b c d x) := by unfold available4; infer_instance

/-- After fixing the first residue to zero, at most two patterns remain.
The absent residues need not be distinct. -/
theorem three_patterns (b c : Z) (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b ≠ c)
    (h1 : ¬available3 b c (0-1)) (h2 : ¬available3 b c (b-2))
    (h3 : ¬available3 b c (c-3)) : (b=1 ∨ b=3) ∧ c=2 := by
  revert b c
  decide +kernel

/-- If h = ±2, a predecessor with both required offsets occurs in every triple. -/
theorem hit_three (b c : Z) (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b ≠ c)
    (h1 : ¬available3 b c (0-1)) (h2 : ¬available3 b c (b-2))
    (h3 : ¬available3 b c (c-3)) :
    (available3 b c 1 ∧ available3 b c 2) ∨
    (available3 b c (b+2) ∧ available3 b c (b+2+2)) := by
  obtain ⟨hb',rfl⟩ := three_patterns b c hb hc hbc h1 h2 h3
  rcases hb' with rfl|rfl <;> decide

/-- All four predecessors force a unique table. -/
theorem four_pattern (b c d : Z) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : ¬available4 b c d (0-1)) (h2 : ¬available4 b c d (b-2))
    (h3 : ¬available4 b c d (c-3)) (h4 : ¬available4 b c d (d-4)) :
    b=1 ∧ c=2 ∧ d=3 := by
  obtain ⟨hb1, rfl⟩ := three_patterns b c hb hc hbc (fun e => h1 (.inl e))
    (fun e => h2 (.inl e)) (fun e => h3 (.inl e))
  rcases hb1 with rfl | rfl <;> revert d <;> decide +kernel

#print axioms three_patterns
#print axioms hit_three
#print axioms four_pattern
end ThreeShifts
