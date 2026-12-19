-- codex-2f29, recovering the fifth centralization in S65.
import Mathlib.Tactic.Group
import Mathlib.Algebra.Group.Commute.Basic

namespace Paired.Shifts
variable {G : Type*} [Group G]

def conj (x g : G) := g⁻¹*x*g

private theorem norm (five : ∀ a : G, a^5 = 1) (v e : G) :
    v * conj v e * conj v (e^2) * conj v (e^3) * conj v (e^4) = 1 := by
  calc
    _ = (v * e⁻¹)^5 * e^5 := by
      unfold conj
      simp only [pow_succ,pow_zero,one_mul]
      group
    _ = 1 := by rw [five,five,one_mul]

private theorem step {v c e : G} {j : ℕ} :
    Commute v (conj (e*c) (c^j)) ↔
      conj (conj v ((c⁻¹)^j)) e = conj v ((c⁻¹)^(j+1)) := by
  unfold Commute SemiconjBy conj
  rw [inv_pow,pow_succ,inv_pow]
  constructor
  · intro h
    calc
      _ = (e⁻¹*c^j) * (v * ((c^j)⁻¹ * (e*c) * c^j)) * ((c^j)⁻¹*c⁻¹) := by group
      _ = _ := by rw [h]; group
  · intro h
    calc
      _ = ((c^j)⁻¹ * e) * (e⁻¹ * (((c^j)⁻¹)⁻¹ * v * (c^j)⁻¹) * e) * (c * c^j) := by group
      _ = _ := by rw [h]; group

private theorem advance (v e : G) (j : ℕ) :
    conj v (e^(j+1)) = conj (conj v (e^j)) e := by
  unfold conj
  rw [pow_succ]
  group

/-- Agreement on three successive transitions gives agreement on the fourth. -/
theorem fourth (five : ∀ a : G, a^5 = 1) (v e c : G)
    (h : ∀ j : ℕ, j < 3 → Commute v (conj (e*c) (c^j))) :
    Commute v (conj (e*c) (c^3)) := by
  have early (j : ℕ) (hj : j ≤ 3) : conj v (e^j) = conj v ((c⁻¹)^j) := by
    induction j with
    | zero => rw [pow_zero,pow_zero]
    | succ j ih =>
      rw [advance,ih (by omega)]
      exact step.mp (h j hj)
  have he := norm five v e
  rw [show conj v e = conj v c⁻¹ by simpa using early 1 (by decide),
      early 2 (by decide), early 3 (by decide)] at he
  apply step.mpr
  rw [← early 3 (by decide), ← advance]
  exact mul_left_cancel (he.trans (norm five v c⁻¹).symm)

theorem recover (five : ∀ a : G, a^5 = 1) (v e c : G) (R : ℕ → G)
    (ratios : ∀ j, (R j)⁻¹ * R (j+1) = conj (e*c) (c^j))
    (h : ∀ j : ℕ, j < 4 → Commute v (R j)) :
    Commute v (R 4) := by
  have hc := fourth five v e c fun j hj => by
    rw [← ratios]
    exact (h j (by omega)).inv_right.mul_right (h (j+1) (by omega))
  rw [← ratios] at hc
  have hd := (h 3 (by decide)).mul_right hc
  rwa [mul_inv_cancel_left] at hd

#print axioms fourth
#print axioms recover

end Paired.Shifts
