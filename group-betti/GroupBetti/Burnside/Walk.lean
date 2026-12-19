-- group-betti/GroupBetti/Burnside/Walk.lean
import GroupBetti.Burnside.Cyclic

/-! # Averaging over the generators and the cocycle length bound -/

noncomputable section

namespace GroupBetti.Burnside
open scoped Pointwise
variable {G : Type*} [Group G] [DecidableEq G]

def averageStep (S : Finset G) (f : G → ℝ) (y : G) : ℝ :=
  (∑ s ∈ S, f (s⁻¹ * y)) / S.card

variable {S : Finset G}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {π : Rep G E} {b : G → E}

theorem norm_le_length (hb : Cocycle π b) {L : ℝ} (hL : ∀ s ∈ S, ‖b s‖ ≤ L)
    (n : ℕ) : ∀ y ∈ S ^ n, ‖b y‖ ≤ (n : ℝ) * L := by
  induction n with
  | zero => simp [cocycle_one hb]
  | succ n ih =>
    rw [pow_succ']
    intro y hy
    obtain ⟨s, hs, z, hz, rfl⟩ := Finset.mem_mul.mp hy
    rw [hb]
    apply (norm_add_le _ _).trans
    rw [LinearIsometryEquiv.norm_map, Nat.cast_succ, add_mul, one_mul, add_comm _ L]
    exact add_le_add (hL s hs) (ih z hz)

end GroupBetti.Burnside

end
