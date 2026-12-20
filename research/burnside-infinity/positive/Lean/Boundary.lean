-- codex-2f29
import Geodesic34
import Separate

namespace Burnside5.Burnside.Positive
open Frontier Filter

/-- All words of length up to 44 are too few to force the fixed pair. -/
theorem first_obstruction (n : ℕ) (h : forced n U V) : 45 ≤ n :=
  Jet.need45 n h

/-- The outstanding part after the finite computations. -/
theorem remaining : Infinite Free.B ↔ ∀ n : ℕ, 45 ≤ n → ¬forced n U V := by
  rw [stages]
  exact ⟨fun h n _ => h n,fun h n e => h n (first_obstruction n e) e⟩

theorem finite_certificate : Finite Free.B ↔ ∃ n : ℕ, 45 ≤ n ∧ forced n U V := by
  constructor
  · intro h
    obtain ⟨n,k⟩ := (complete (show ev U = ev V by
      rw [U,V,read,read]; exact finite_iff.mp h)).exists
    exact ⟨n,first_obstruction n k,k⟩
  · rintro ⟨n,_,h⟩
    have e := sound h
    rw [U,V,read,read] at e
    exact finite_iff.mpr e

#print axioms first_obstruction
#print axioms remaining
#print axioms finite_certificate
end Burnside5.Burnside.Positive
