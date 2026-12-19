-- codex-8e3d, #138
import Mathlib.Tactic.Group
import Mathlib.Algebra.Group.Commute.Basic

/-!
Ordinary word identities for the shifted alternating test.
The coset enumeration and finite quotient comparison are separate checks.
-/
namespace BurnsideShifted

variable {G : Type*} [Group G]

def cj (a b : G) := b⁻¹ * a * b
def cm (a b : G) := a⁻¹ * cj a b
def g (m n : G) := (n^2)⁻¹ * m
def A (m n : G) := cm m ((cj m n)^2)
def B (m n : G) := cm (cj m (n^2))⁻¹ ((cj m n)^2)⁻¹
def row (x n : G) (i : ℕ) := cj x (n^i)

theorem change (m n : G) : cj m (m^2*n) = cj m n := by
  unfold cj
  group

theorem inverted (m n : G) : cj (g m⁻¹ n⁻¹) (n^2) = (g m n)⁻¹ := by
  unfold g cj
  group

theorem second (m n : G) : cj (A m⁻¹ n⁻¹) (n^2) = B m n := by
  simp only [A, B, cm, cj, pow_two]
  group

theorem inverse_central (m n : G) (h : Commute (A m⁻¹ n⁻¹) (g m⁻¹ n⁻¹)) :
    Commute (B m n) (g m n) := by
  have hc : Commute (cj (A m⁻¹ n⁻¹) (n^2)) (cj (g m⁻¹ n⁻¹) (n^2)) := by
    unfold Commute SemiconjBy cj
    simp only [mul_assoc, mul_inv_cancel_left]
    rw [← mul_assoc (A _ _) (g _ _) _, h.eq]
    group
  rw [inverted, second] at hc
  simpa using hc.inv_right

theorem disjoint (m n : G) (h : Commute (A m n) (g m n)) :
    A m n = cm ((cj m (n^3))^2) (cj m (n^2))⁻¹ := by
  calc
    A m n = cj (A m n) (g m n)⁻¹ := by
      rw [cj, inv_inv, ← h.eq, mul_assoc, mul_inv_cancel, mul_one]
    _ = _ := by
      simp only [A, cm, cj, g, pow_two, pow_succ n 2]
      group

theorem collapse (m n : G) (h : Commute (A m n) (g m n)) :
    A m n * B m n =
      cj (cm ((cj m (n^3))^2 * (cj m n)^2) (cj m (n^2))⁻¹) ((cj m n)^2)⁻¹ := by
  rw [disjoint m n h]
  unfold B
  generalize (cj m (n^3))^2 = a
  generalize (cj m (n^2))⁻¹ = b
  generalize (cj m n)^2 = c
  unfold cm cj
  group

theorem centered (m n : G) :
    A m n * B m n =
      cj (cm ((cj m n)^2) (m * cj (cj m (n^2)) ((cj m n)^2)⁻¹)⁻¹) m := by
  unfold A B
  generalize (cj m n)^2 = f
  generalize cj m (n^2) = w
  unfold cm cj
  group

theorem adjacent (m n : G) (h : Commute (A m n) (g m n)) :
    cj (A m n) m⁻¹ = cj (A m n) (n^2)⁻¹ := by
  rw [cj, cj, inv_inv, inv_inv]
  unfold g at h
  have ht := congrArg (fun z ↦ n^2 * z * m⁻¹) h.eq
  symm
  convert ht using 1 <;> group

def rowWord (x n : G) : G :=
  x⁻¹ * (row x n 3)⁻¹ * x⁻¹ * row x n 4 * row x n 3 * row x n 1

theorem spelling (m n : G) (h : n^5 = 1) : A m n = rowWord (g m n) n := by
  calc
    A m n = m⁻¹ * (cj m n)⁻¹ * n^5 * (cj m n)⁻¹ * (n^5)⁻¹ * m * (cj m n)^2 := by
      rw [h]
      simp only [A, cm, cj, pow_two]
      group
    _ = _ := by
      simp only [rowWord, row, g, cj, pow_two, pow_one]
      group

#print axioms change
#print axioms inverted
#print axioms second
#print axioms inverse_central
#print axioms disjoint
#print axioms collapse
#print axioms centered
#print axioms adjacent
#print axioms spelling

end BurnsideShifted
