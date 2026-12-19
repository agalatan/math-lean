-- group-betti/GroupBetti/RDPowers.lean
import GroupBetti.RDBase

/-! # Exact moment norms of finite group-algebra sums -/
namespace GroupBetti.MW.RD
open MW.VN
variable {G : Type*} [Nonempty G]

theorem norm_sa_pow {A : Op G} (h : IsSelfAdjoint A) (j : ℕ) :
    ‖A^j‖ = ‖A‖^j := by
  let : Nontrivial (V G) := by
    classical
    let x := Classical.arbitrary G
    refine ⟨e x,0,fun h => ?_⟩
    have he := congrArg (fun v : V G => v x) h
    simp [e_apply] at he
  apply le_antisymm (norm_pow_le A j)
  by_cases h0 : A = 0
  · subst A
    cases j <;> simp
  have hp : 0 < ‖A‖ := norm_pos_iff.mpr h0
  have hh : j + (2^j-j) = 2^j := Nat.add_sub_of_le (Nat.lt_two_pow_self (n:=j)).le
  apply le_of_mul_le_mul_right _ (pow_pos hp (2^j-j))
  rw [← pow_add,hh,← h.norm_pow_two_pow]
  calc
    ‖A ^ 2 ^ j‖ = ‖A^j * A^(2^j-j)‖ := by rw [← pow_add,hh]
    _ ≤ _ := (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (norm_pow_le A _) (norm_nonneg _))

theorem norm_moment (A : Op G) (j : ℕ) :
    ‖(star A * A)^j‖ = ‖A‖^(2*j) := by
  rw [norm_sa_pow (IsSelfAdjoint.star_mul_self A),CStarRing.norm_star_mul_self,pow_mul,sq]

end GroupBetti.MW.RD
