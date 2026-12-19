-- codex-8e3d, #133
import Mathlib.Tactic.Group
import Mathlib.Algebra.Group.Commute.Basic

/-!
The five translates of the S4 commutation and the resulting inner equation.
The commutator convention is [x,y] = x⁻¹ y⁻¹ x y.
-/
namespace BurnsideEdgeLaw

variable {G : Type*} [Group G]

def cj (a b : G) := b⁻¹ * a * b
def cm (a b : G) := a⁻¹ * cj a b

def inner (a c : G) := cm a ((cj a c)^2)
def first (a c : G) := cj a ((cj a c)^2) * cj a (c^2)
def second (a c : G) := a * cj (cj a ((cj a c)^2)) (c^2)
def ratio (a c : G) := (second a c)⁻¹ * first a c
def shift (a t : G) (i : ℕ) := (second a (cj a t))⁻¹ * (a^i * t)^2

theorem same (a t : G) (i : ℕ) : cj a (a^i * t) = cj a t := by
  unfold cj
  group

theorem inner_eq (a c : G) :
    ratio a c = cj (cm (inner a c) ((c^2)⁻¹ * a)) (c^2) := by
  simp only [ratio, first, second, inner, cm, cj, pow_two]
  group

theorem ratio_one (a c : G) :
    ratio a c = 1 ↔ Commute (inner a c) ((c^2)⁻¹ * a) := by
  rw [inner_eq, cj, mul_assoc, inv_mul_eq_one, eq_comm, mul_eq_right]
  rw [cm, cj, inv_mul_eq_one, mul_assoc, eq_comm, inv_mul_eq_iff_eq_mul]
  rfl

theorem shifts (a t : G) (i : ℕ) :
    (shift a t i)⁻¹ * shift a t (i+1) =
      cj (cj (cj a t) t * cj a t) ((cj a t)^i) := by
  have p : (cj a t)^i = t⁻¹ * a^i * t := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, ih, cj, pow_succ]; group
  rw [p]
  simp only [shift, cj, pow_two, pow_succ a i]
  group

theorem orbit (a t v : G) (h : ∀ i : ℕ, Commute v (shift a t i)) (i : ℕ) :
    Commute v (cj (cj (cj a t) t * cj a t) ((cj a t)^i)) := by
  rw [← shifts]
  exact (h i).inv_right.mul_right (h (i+1))

#print axioms same
#print axioms inner_eq
#print axioms ratio_one
#print axioms shifts
#print axioms orbit

end BurnsideEdgeLaw
