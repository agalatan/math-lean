-- codex-2f29
import Positive34
import Tail
namespace Burnside5.Burnside.Positive
open Frontier Filter

def asWord (s : String) : W := FreeMonoid.ofList (s.toList.map (fun c => decide (c ≠ 'a')))
abbrev U := asWord left
abbrev V := asWord right

theorem lengths34 : len U = 34 ∧ len V = 29 := by decide +kernel

theorem read (s : String) : ev (asWord s) = value Free.x Free.y s.toList := by
  unfold asWord value
  induction s.toList with
  | nil => exact map_one ev
  | cons c t ih =>
    rw [List.map_cons,FreeMonoid.ofList_cons,map_mul,ih,List.map_cons,List.prod_cons]
    by_cases h : c = 'a' <;> simp [h,ev,Free.x,Free.y]

theorem fixed_pair : Infinite Free.B ↔ ev U ≠ ev V := by
  rw [U,V,read,read,infinite_iff]

/-- Separation at every finite stage for this single fixed pair suffices. -/
theorem stages : Infinite Free.B ↔ ∀ n : ℕ, ¬ forced n U V := by
  rw [fixed_pair]
  constructor
  · exact fun h _ e => h (sound e)
  intro h e
  obtain ⟨n,k⟩ := (complete e).exists
  exact h n k

/-- Only the forward implication here needs a finite-model calculation.
The backward implication follows from the lengths and the pair identity. -/
theorem shortest (unique : ∀ w, len w < 34 → ev U = ev w → w = V) :
    Infinite Free.B ↔ Geo U := by
  rw [fixed_pair]
  constructor
  · intro h w l e
    rw [lengths34.1] at l
    exact h (e.trans (congrArg ev (unique w l e)))
  intro h
  exact h V (by rw [lengths34.1,lengths34.2]; decide)

def Isolated (w : W) : Prop := ∀ t, len t ≤ len w → ev t = ev w → t = w

/-- This predicate has just 33 solutions of length at most 34. -/
def Allowed (t : W) : Prop :=
  t = U ∨ t = V ∨ ∃ l r : W, ∃ i : Bool, l*r = V ∧ t = l*(letter i)^5*r

theorem padded {t : W} (h : Allowed t) : t = U ∨ ev t = ev V := by
  rcases h with e|e|⟨l,r,i,he,rfl⟩
  · exact Or.inl e
  · exact Or.inr (congrArg ev e)
  right
  rw [← he,map_mul,map_mul,map_pow,Free.five,mul_one,map_mul]

/-- A single finite-ball test, separated out as the hypothesis fiber.
The map π can be the HWW projection. -/
theorem isolated_iff {R : Type*} (π : Free.B → R)
    (fiber : ∀ t, len t ≤ 34 → π (ev t) = π (ev U) → Allowed t) :
    Infinite Free.B ↔ Isolated U := by
  rw [fixed_pair]
  constructor
  · intro neq t len_t e
    rw [lengths34.1] at len_t
    rcases padded (fiber t len_t (congrArg π e)) with h|h
    · exact h
    · exact False.elim (neq (e.symm.trans h))
  · intro h eq
    have e := congrArg len (h V (by rw [lengths34.1,lengths34.2]; decide) eq.symm)
    rw [lengths34.1,lengths34.2] at e
    contradiction

#print axioms isolated_iff
#print axioms fixed_pair
#print axioms stages
#print axioms shortest
end Burnside5.Burnside.Positive
