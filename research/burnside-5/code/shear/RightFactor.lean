-- codex-8e3d, #127
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.NoncommRing

/-!
Compression of an obstruction to left inversion to one conjugated summand.
T is the additive trace. J reverses products. The map D on inputs accounts
for the sign of X under J. There is no direct-finiteness assumption.
-/
namespace BurnsideRightFactor

variable {A : Type*} [Ring A]

def Left (a : A) : Prop := ∃ b : A, b * a = 1

theorem swap (a b : A) (h : Left (1 - a * b)) : Left (1 - b * a) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨1 + b * c * a, ?_⟩
  calc
    _ = 1 - b * a + b * (c * (1 - a * b)) * a := by noncomm_ring
    _ = 1 := by rw [hc, mul_one, sub_add_cancel]

/-- Pull a left inverse back through the last added term. -/
theorem pullback (X d b u v : A) (hu : u = 1 - X * d) (hx : X * X = 0)
    (vu : v * u = 1)
    (tail : Left (1 - d * X)) (single : Left (1 - u * b * v * X)) :
    Left (1 - (b + d) * X) := by
  obtain ⟨p, hp⟩ := tail
  obtain ⟨q, hq⟩ := single
  have xu : X * u = X := by rw [hu, mul_sub, mul_one, ← mul_assoc, hx, zero_mul, sub_zero]
  have xv : v * X * (1 - d * X) = X := by
    calc
      _ = v * (u * X) := by rw [hu]; noncomm_ring
      _ = X := by rw [← mul_assoc, vu, one_mul]
  have eq : u * (1 - (b + d) * X) = (1 - u * b * v * X) * u * (1 - d * X) := by
    rw [sub_mul, one_mul, mul_assoc (u * b * v), xu, sub_mul,
      mul_assoc (u * b * v), mul_assoc (u * b), ← mul_assoc v, xv]
    noncomm_ring
  refine ⟨p * (v * (q * u)), ?_⟩
  rw [mul_assoc, mul_assoc, mul_assoc, eq, ← mul_assoc q, ← mul_assoc q, hq,
      one_mul, ← mul_assoc v, vu, one_mul, hp]

/-- Lists allow repeated terms, so prime field coefficients are automatic. -/
theorem compress (T D : A →+ A) (J : A → A) (X : A) (S : Set A)
    (hx : X * X = 0) (jone : J 1 = 1) (jmul : ∀ a b, J (a * b) = J b * J a)
    (dual : ∀ a, J (1 - T (D a) * X) = 1 - X * T a)
    (closed : ∀ a ∈ S, D a ∈ S)
    (l : List A) (mem : ∀ a ∈ l, a ∈ S) (bad : ¬ Left (1 - T l.sum * X)) :
    ∃ b ∈ S, ∃ d u v : A, u = 1 - X * T d ∧ v * u = 1 ∧ u * v = 1 ∧
      ¬ Left (1 - u * T b * v * X) := by
  by_contra absent
  suffices all : ∀ n : ℕ, ∀ m : List A, m.length ≤ n → (∀ a ∈ m, a ∈ S) → Left (1 - T m.sum * X) from
    bad (all l.length l le_rfl mem)
  intro n
  induction n with
  | zero =>
    intro m len _
    have e : m = [] := by simpa using len
    exact ⟨1, by simp [e]⟩
  | succ n ih =>
    intro m len
    cases m with
    | nil =>
      intro _
      exact ⟨1, by simp⟩
    | cons b r =>
      intro hm
      have hr : ∀ a ∈ r, a ∈ S := fun a ha => hm a (List.mem_cons_of_mem _ ha)
      have left := ih r (by simpa using len) hr
      have dr : ∀ a ∈ r.map D, a ∈ S := by
        intro a ha
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
        exact closed _ (hr c hc)
      obtain ⟨w, hw⟩ := ih (r.map D) (by simpa using len) dr
      rw [← map_list_sum] at hw
      have right := congrArg J hw
      rw [jmul, dual, jone] at right
      obtain ⟨v, hv⟩ := swap _ _ left
      have vw : v = J w := by rw [← mul_one v, ← right, ← mul_assoc, hv, one_mul]
      have uv : (1 - X * T r.sum) * v = 1 := by rw [vw, right]
      rw [List.sum_cons, map_add]
      apply pullback _ _ _ _ _ rfl hx hv left
      by_contra ne
      exact absent ⟨b, hm b (by simp), r.sum, _, v, rfl, hv, uv, ne⟩

/-- Changing a trace without changing its product between two copies
of the factor preserves the test. -/
theorem changeTrace (X a b : A) (eq : X * (b - a) * X = 0)
    (h : Left (1 - a * X)) : Left (1 - b * X) := by
  obtain ⟨q, hq⟩ := h
  have sq : (b - a) * X * ((b - a) * X) = 0 := by
    rw [mul_assoc, ← mul_assoc X, eq, mul_zero]
  have e : (1 - b * X) * (1 + (b - a) * X) = 1 - a * X := by
    rw [mul_add, mul_one, sub_mul, one_mul, mul_assoc b, ← mul_assoc X, eq, mul_zero]
    noncomm_ring
  have f : (1 - a * X) * (1 - (b - a) * X) = 1 - b * X := by
    rw [← e, mul_assoc, mul_sub, mul_one, add_mul, one_mul, sq, add_zero, add_sub_cancel_right,
      mul_one]
  refine ⟨(1 + (b - a) * X) * q, ?_⟩
  rw [← f, mul_assoc, ← mul_assoc q, hq, one_mul, mul_sub, mul_one, add_mul, one_mul, sq,
    add_zero, add_sub_cancel_right]

theorem prefixStep (X a b u v : A) (hu : u = 1 - X * a)
    (hx : X * X = 0) (uv : u * v = 1) :
    (1 - X * (a + b)) * v = 1 - X * (u * b * v) := by
  have xu : X * u = X := by rw [hu, mul_sub, mul_one, ← mul_assoc, hx, zero_mul, sub_zero]
  rw [mul_add, ← sub_sub, ← hu, sub_mul, uv, ← mul_assoc X, ← mul_assoc X, xu]

#print axioms changeTrace
#print axioms prefixStep
#print axioms swap
#print axioms pullback
#print axioms compress

end BurnsideRightFactor
