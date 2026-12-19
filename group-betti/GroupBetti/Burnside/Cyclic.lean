-- group-betti/GroupBetti/Burnside/Cyclic.lean
import GroupBetti.Statement.Hilbert

/-! # Cyclic identities for crossed homomorphisms -/

noncomputable section

namespace GroupBetti.Burnside
open Finset
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {π : Rep G E} {b : G → E}

theorem rep_mul (π : Rep G E) (g h : G) (v : E) :
    π (g*h) v = π g (π h v) := by
  rw [map_mul]
  rfl

theorem cocycle_one (hb : Cocycle π b) : b 1 = 0 := by
  simpa using hb 1 1

theorem cocycle_pow_sum (hb : Cocycle π b) (g : G) (n : ℕ) :
    b (g^n) = ∑ i ∈ range n, π (g^i) (b g) := by
  induction n with
  | zero => simp [cocycle_one hb]
  | succ n ih => rw [pow_succ, hb, ih, sum_range_succ]

theorem cyclic_sum (hb : Cocycle π b) {g : G} {m : ℕ} (hm : g ^ m = 1) :
    (∑ i ∈ range m, π (g^i) (b g)) = 0 := by
  rw [← cocycle_pow_sum hb, hm, cocycle_one hb]

end GroupBetti.Burnside

end
