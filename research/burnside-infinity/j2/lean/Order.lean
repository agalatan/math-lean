import Translate
import J2Automorphism

namespace Burnside5.Burnside.J2Grid
open Free
set_option maxHeartbeats 1500000
/-- If the indices on the left are 0,1,2,3,4, the four free indices on the right
must either vanish or give the J₂ order. The latter is equivalent to J₂ = 1. -/
theorem one_column (p q r s : Idx) (i : p.val/5 = 1) :
    test 0 p q r s = 1 ↔ (p=5 ∧ q=10 ∧ r=15 ∧ s=20) ∨
      (p=8 ∧ q=11 ∧ r=19 ∧ s=22 ∧ J1Half.eval x y ImageComm.J2 = 1) := by
  rw [test, classify]
  constructor
  · rintro ⟨rfl,rfl,rfl,h⟩
    rcases h with a|a|a|⟨a,b⟩|⟨a,_⟩
    · omega
    · have hp : p = 5 := (by decide : ∀ t : Idx, t.val/5=1 → t.val%5=0 → t=5) p i a
      subst p
      exact .inl (by decide)
    · subst p; contradiction
    · subst p
      exact .inr ⟨rfl, rfl, rfl, rfl, b⟩
    · subst p; contradiction
  · rintro (⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,h⟩)
    · exact ⟨rfl,rfl,rfl,.inr (.inl rfl)⟩
    · exact ⟨rfl,rfl,rfl,.inr (.inr (.inr (.inl ⟨rfl,h⟩)))⟩

/-- Among products beginning with Y₀ and followed by terms from Y₁,…,Y₄,
even with repetition allowed, the only possible relation is J₂ itself. -/
theorem only_order (p q r s : Idx) (i : p=8 ∨ p=11 ∨ p=19 ∨ p=22) :
    test 0 p q r s = 1 ↔ p=8 ∧ q=11 ∧ r=19 ∧ s=22 ∧ J1Half.eval x y ImageComm.J2 = 1 := by
  constructor
  · intro h
    have e := rigidity p q r s h
    have hp : p = 8 := by
      have u : legal p = true := by
        change ((legal p && q == progression 2 p) && r == progression 3 p && s == progression 4 p) = true at e
        simp only [Bool.and_eq_true] at e
        exact e.1.1.1
      exact (by decide : ∀ t : Idx, t=8 ∨ t=11 ∨ t=19 ∨ t=22 → legal t = true → t=8) p i u
    subst p
    exact ((one_column _ _ _ _ rfl).mp h).resolve_left (by rintro ⟨e,_⟩; contradiction)
  · rintro ⟨rfl,rfl,rfl,rfl,h⟩
    exact (one_column _ _ _ _ rfl).mpr (.inr ⟨rfl,rfl,rfl,rfl,h⟩)

#print axioms one_column
#print axioms only_order
end Burnside5.Burnside.J2Grid
