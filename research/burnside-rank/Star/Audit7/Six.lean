import StatementAndAdjacency

/-! A six-placement identity. All the word identities hold in arbitrary groups. -/
namespace Wheel125.Six

variable {G : Type*} [Group G]

def place (t x : G) : G := t * x * t⁻¹

def h (u v : G) := u * v
def r (u v : G) := u * v * u * v^2
def s (u v : G) := u^2 * v * u * v
def k (u v : G) := place (h u v)⁻¹ (s u v)⁻¹

theorem split (u v : G) : r u v = (h u v)^5 * k u v := by
  unfold r k s h place
  simp only [pow_succ, pow_zero, one_mul]
  group

theorem expand (a b : G) :
    (a*b)^5 = a * place b a * place (b^2) a * place (b^3) a *
      place (b^4) a * b^5 := by
  unfold place
  simp only [pow_succ, pow_zero, one_mul]
  group

theorem six (u v : G) :
    let a := (h u v)^5
    let b := k u v
    (r u v)^5 = a * place b a * place (b^2) a * place (b^3) a *
      place (b^4) a * place (h u v)⁻¹ ((s u v)^5)⁻¹ := by
  dsimp only
  rw [split, expand]
  have e : (k u v)^5 = place (h u v)⁻¹ ((s u v)^5)⁻¹ := by
    unfold k place
    simp only [pow_succ, pow_zero, one_mul]
    group
  rw [e]

theorem same_law (u v : G) (a : (h u v)^5 = 1) :
    (r u v)^5 = 1 ↔ (s u v)^5 = 1 := by
  have e : (k u v)^5 = place (h u v)⁻¹ ((s u v)^5)⁻¹ := by
    unfold k place
    simp only [pow_succ, pow_zero, one_mul]
    group
  rw [split, a, one_mul, e]
  unfold place
  constructor
  · intro l
    have z := congrArg (fun z => h u v * z * (h u v)⁻¹) l
    group at z
    simpa using z
  · intro z
    simp [z]

theorem span (u v : G) (N : Subgroup G) [N.Normal]
    (a : (h u v)^5 ∈ N) : (r u v)^5 ∈ N ↔ (s u v)^5 ∈ N := by
  let f := QuotientGroup.mk' N
  have ker (x : G) : f x = 1 ↔ x ∈ N := QuotientGroup.eq_one_iff x
  have b := same_law (f u) (f v) (by
    unfold h
    rw [← map_mul, ← map_pow, ker]
    exact a)
  unfold r s at *
  simp only [← map_pow, ← map_mul, ker] at b
  exact b

#print axioms six
#print axioms same_law
#print axioms span
end Wheel125.Six
