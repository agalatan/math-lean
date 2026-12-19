-- Burnside5/Directions/ProjectiveCount.lean
import Std

namespace Burnside5

/-! Counting common zeros by projective linear combinations over the field of five elements. -/
namespace Burnside.ProjectiveCount

abbrev K := Fin 5

def score (x : K) : Int := if x = 0 then 4 else -1

/-- Sum over all coefficient vectors with the given fixed offset. -/
def full : List K → K → Int
  | [], a => score a
  | x :: xs, a => full xs a + full xs (a + x) + full xs (a + 2*x)
                   + full xs (a + 3*x) + full xs (a + 4*x)

/-- The first nonzero coefficient is normalized to one. -/
def projective : List K → Int
  | [] => 0
  | x :: xs => full xs x + projective xs

def vanishes (v : List K) := v.all (· == 0)

theorem score_cancel : ∀ a x : K, x ≠ 0 →
    score a + score (a+x) + score (a+2*x) + score (a+3*x) + score (a+4*x) = 0 := by
  decide

theorem full_eval (v : List K) (a : K) :
    full v a = if vanishes v then 5^v.length * score a else 0 := by
  induction v generalizing a with
  | nil => simp [full, vanishes]
  | cons x v ih =>
    by_cases h : vanishes v = true
    · by_cases hx : x = 0
      · subst x
        simp [full, ih, h, show vanishes (0 :: v) = true by simpa [vanishes] using h,
          Int.pow_succ, Int.mul_right_comm (5^v.length) 5 (score a)]
        omega
      · have hz : vanishes (x :: v) = false := by simp [vanishes, hx]
        simp only [full, ih, h, hz, ↓reduceIte, Bool.false_eq_true]
        rw [← Int.mul_add, ← Int.mul_add, ← Int.mul_add, ← Int.mul_add, score_cancel a x hx]
        simp
    · have hz : vanishes (x :: v) = false := by simp [vanishes] at h ⊢; simp [h]
      simp [full, ih, hz, h]

theorem projective_eval (v : List K) :
    1 + projective v = if vanishes v then (5 : Int)^v.length else 0 := by
  induction v with
  | nil => simp [projective, vanishes]
  | cons x v ih =>
    by_cases h : vanishes v = true
    · by_cases hx : x = 0
      · subst x
        have hz : vanishes (0 :: v) = true := by simpa [vanishes] using h
        simp [projective, full_eval, hz, h, score, Int.pow_succ] at ih ⊢
        omega
      · have hz : vanishes (x :: v) = false := by simp [vanishes, hx]
        simp [projective, full_eval, hz, h, score, hx] at ih ⊢
        omega
    · have hz : vanishes (x :: v) = false := by simp [vanishes] at h ⊢; simp [h]
      simp [projective, full_eval, hz, h] at ih ⊢
      omega

/-- Each row contains the values of the equations at one point. -/
theorem count (n : Nat) (rows : List (List K)) (hlen : ∀ v ∈ rows, v.length = n) :
    (rows.length : Int) + (rows.map projective).sum =
      5^n * ((rows.filter vanishes).length : Int) := by
  induction rows with
  | nil => simp
  | cons v vs ih =>
    have hv := hlen v (by simp)
    have hi := ih (fun w hw => hlen w (by simp [hw]))
    have hp := projective_eval v
    cases h : vanishes v <;>
      simp [List.filter, h, hv, Int.mul_add] at hp ⊢ <;> omega

/-- The diagonal pivot step, with d^3 equal to the inverse of d. -/
theorem square_completion : ∀ d v w : K, d ≠ 0 →
    d*(v+d^3*w)^2-d^3*w^2 = d*v^2+2*v*w := by decide

end Burnside.ProjectiveCount

end Burnside5
