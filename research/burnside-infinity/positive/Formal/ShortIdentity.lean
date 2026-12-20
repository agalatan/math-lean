import Frontier
-- codex-2f29
/-! Reduction from cyclic shortening data to all positive identities on a
bounded ball. The external enumeration is an explicit hypothesis. -/

namespace Frontier
variable {G : Type} [Group G]

/-- Every cyclic word of length at most the cutoff that is trivial in G
has either an identity certificate or a shortening of one of its rotations.
The equality certificates are taken in the ordinary free Burnside group. -/
def CircularCheck (π : W →* G) (cutoff : ℕ) : Prop :=
  ∀ w : W, len w ≤ cutoff → π w = 1 →
    ev w = 1 ∨ ∃ l r s t : W, w = l * r ∧ r * l = s * t ∧
       ∃ u : W, len u < len s ∧ π s = π u ∧ ev s = ev u

private theorem rotate_eq_one {H : Type*} [Group H] {l r : H} (e : l * r = 1) :
    r * l = 1 := by
  have t := eq_inv_of_mul_eq_one_left e
  rw [t, mul_inv_cancel]

theorem CircularCheck.identity {π : W →* G} {cutoff : ℕ} (check : CircularCheck π cutoff)
    (w : W) (bound : len w ≤ cutoff) (h : π w = 1) : ev w = 1 := by
  induction w using WellFounded.induction (measure len).wf with
  | h w ih =>
    rcases check w bound h with e | ⟨l,r,s,t,e,ht,u,lt,proj,same⟩
    · exact e
    have short : len (u*t) < len w := by
      have hh := congrArg len ht
      rw [len_mul,len_mul] at hh
      rw [e,len_mul,len_mul]
      omega
    rw [e,map_mul] at h ⊢
    have hn : π (u*t) = 1 := by
      rw [map_mul, ← proj, ← map_mul, ← ht, map_mul]
      exact rotate_eq_one h
    have hi := ih (u*t) short (short.le.trans bound) hn
    rw [map_mul, ← same, ← map_mul, ← ht, map_mul] at hi
    exact rotate_eq_one hi

/-- All pairs with a short positive inverse in the quotient are settled. -/
theorem CircularCheck.pair55 {π : W →* G} (check : CircularCheck π 55)
    (div : ∀ w : W, π w = 1 → 5 ∣ len w)
    {n : ℕ} (u v t : W) (hu : len u ≤ n) (hv : len v ≤ n)
    (ht : len t + n ≤ 59) (eq : π u = π v) (inv : π t = (π v)⁻¹) : ev u = ev v := by
  have pr (w : W) (hw : len w ≤ n) (e : π w = π v) : ev (w*t) = 1 := by
    have id : π (w*t) = 1 := by rw [map_mul,e,inv,mul_inv_cancel]
    apply check.identity _ _ id
    have d := div _ id
    rw [len_mul] at d ⊢
    omega
  apply mul_right_cancel (b := ev t)
  rw [← map_mul, ← map_mul, pr u hu eq, pr v hv rfl]

#print axioms CircularCheck.identity
#print axioms CircularCheck.pair55
end Frontier
