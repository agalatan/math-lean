import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Positive binary paths and their Schreier products. -/

namespace Wheel125

/-- Positive words, with false denoting the first generator and true the second. -/
abbrev W := List Bool

variable {G : Type*} [Group G]

/-- Evaluate in reading order. -/
def eval (x y : G) : W → G
  | [] => 1
  | b :: w => (if b then y else x) * eval x y w

/-- Endpoint of a word starting at an arbitrary vertex. -/
def walk (step : ℕ → Bool → ℕ) (u : ℕ) : W → ℕ
  | [] => u
  | b :: w => walk step (step u b) w

/-- Positive edge identifiers in reading order, retaining every traversal. -/
def route (step : ℕ → Bool → ℕ) (u : ℕ) : W → List ℕ
  | [] => []
  | b :: w => (2 * u + (if b then 1 else 0)) :: route step (step u b) w

/-- Schreier label for edge number n, using arbitrary representative words. -/
def edge (x y : G) (step : ℕ → Bool → ℕ) (rep : ℕ → W) (n : ℕ) : G :=
  eval x y (rep (n / 2)) * (if n % 2 = 0 then x else y) *
    (eval x y (rep (step (n / 2) (decide (n % 2 = 1)))))⁻¹

variable (x y : G) (step : ℕ → Bool → ℕ) (rep : ℕ → W)

@[simp] theorem eval_nil : eval x y [] = 1 := rfl

@[simp] theorem eval_cons (b : Bool) (w : W) :
    eval x y (b :: w) = (if b then y else x) * eval x y w := rfl

@[simp] theorem eval_append (v w : W) :
    eval x y (v ++ w) = eval x y v * eval x y w := by
  induction v with
  | nil => simp
  | cons b v ih => simp [ih, mul_assoc]

@[simp] theorem walk_nil (u : ℕ) : walk step u [] = u := rfl

@[simp] theorem walk_cons (u : ℕ) (b : Bool) (w : W) :
    walk step u (b :: w) = walk step (step u b) w := rfl

@[simp] theorem walk_append (u : ℕ) (v w : W) :
    walk step u (v ++ w) = walk step (walk step u v) w := by
  induction v generalizing u with
  | nil => rfl
  | cons b v ih => exact ih (step u b)

@[simp] theorem route_nil (u : ℕ) : route step u [] = [] := rfl

@[simp] theorem route_cons (u : ℕ) (b : Bool) (w : W) :
    route step u (b :: w) = (2 * u + (if b then 1 else 0)) :: route step (step u b) w := rfl

@[simp] theorem route_append (u : ℕ) (v w : W) :
    route step u (v ++ w) = route step u v ++ route step (walk step u v) w := by
  induction v generalizing u with
  | nil => rfl
  | cons b v ih => simp [ih]

theorem edge_step (u : ℕ) (b : Bool) :
    edge x y step rep (2 * u + (if b then 1 else 0)) =
      eval x y (rep u) * (if b then y else x) * (eval x y (rep (step u b)))⁻¹ := by
  cases b
  · have hd : 2 * u / 2 = u := by omega
    have hm : 2 * u % 2 = 0 := by omega
    simp [edge, hd, hm]
  · have hd : (2 * u + 1) / 2 = u := by omega
    have hm : (2 * u + 1) % 2 = 1 := by omega
    simp [edge, hd, hm]

/-- All intermediate representative words cancel. No transversal assumptions are needed. -/
theorem route_prod (u : ℕ) (w : W) :
    ((route step u w).map (edge x y step rep)).prod =
      eval x y (rep u) * eval x y w * (eval x y (rep (walk step u w)))⁻¹ := by
  induction w generalizing u with
  | nil => simp
  | cons b w ih =>
    rw [route_cons, List.map_cons, List.prod_cons, edge_step, ih, walk_cons, eval_cons]
    simp only [mul_assoc, inv_mul_cancel_left]

/-- A loop based at a vertex with trivial representative has the original word value. -/
theorem route_prod_loop (u : ℕ) (w : W) (h : walk step u w = u)
    (hu : eval x y (rep u) = 1) :
    ((route step u w).map (edge x y step rep)).prod = eval x y w := by
  rw [route_prod, h, hu]
  simp

#print axioms eval_append
#print axioms walk_append
#print axioms route_append
#print axioms edge_step
#print axioms route_prod
#print axioms route_prod_loop

end Wheel125
