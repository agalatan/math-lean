-- Burnside5/Core/Charge.lean
import Burnside5.Core.RootTest
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace Burnside5

namespace Burnside.Charge
open Finset

/-- At a boundary point the net signed multiplicity is one modulo five. -/
theorem point (p n d : ℤ) (hp : 0 ≤ p) (hn : 0 ≤ n) (h : p - n = 1 + 5*d) :
    4 ≤ 4*p + n := by omega

/-- The selected line has coefficient one or two in absolute value.
At a point outside the boundary it must be cancelled modulo five. -/
theorem outside (p n d : ℤ) (hp : 0 ≤ p) (hn : 0 ≤ n)
    (h : p - n = 5*d) (a : ℤ) (ha : 0 ≤ a) (ha' : a ≤ 2)
    (side : a ≤ p ∨ a ≤ n) : 0 ≤ p + n - 2*a := by omega

/-- Signed incidence scores, multiplied by four to remove all denominators.
A column represents a single copy of a line with its chosen sign. -/
theorem charge {α β : Type} (P : Finset α) (L : Finset β)
    (f : α → β → ℤ) (w : α → ℤ) (B : ℤ)
    (points : ∀ p ∈ P, 4*w p ≤ ∑ l ∈ L, f p l)
    (lines : ∀ l ∈ L, (∑ p ∈ P, f p l) ≤ 4*B) :
    (∑ p ∈ P, w p) ≤ L.card*B := by
  have h : (∑ p ∈ P, 4*w p) ≤ (∑ l ∈ L, 4*B) := by
    refine le_trans (sum_le_sum points) ?_
    rw [sum_comm]
    exact sum_le_sum lines
  rw [← mul_sum, sum_const, nsmul_eq_mul] at h
  linarith

theorem lengths (m n : ℕ) (x : 2040000 ≤ (m : ℤ)*100005)
    (y : 1822224 ≤ (n : ℤ)*100005) (mx : m % 2 = 0) (ny : n % 2 = 0) :
    22 ≤ m ∧ 20 ≤ n ∧ 42 ≤ m+n := by omega

end Burnside.Charge

end Burnside5
