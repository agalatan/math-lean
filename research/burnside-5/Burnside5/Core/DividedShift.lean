-- Burnside5/Core/DividedShift.lean
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic

namespace Burnside5

/-!
Recovering smaller shifts from a single coefficient table.
All indices start at zero. An index shifted below zero contributes zero.
-/
namespace Burnside.DividedShift

section Tables

variable {A : Type*} [AddCommGroup A]

/-- At level r the first table is translated r−1 rows,
and the second table r−1 columns. -/
def H (B Q : ℕ → ℕ → A) (r i j : ℕ) : A :=
  (if r-1 ≤ i then B (i-(r-1)) j + Q (i-(r-1)) j else 0) -
  (if r-1 ≤ j then Q i (j-(r-1)) else 0)

theorem one (B Q : ℕ → ℕ → A) (i j : ℕ) : H B Q 1 i j = B i j := by
  simp [H]

/-- The two windows do not see the unwanted translates.
Neither primality nor a lower bound of five on n is needed. -/
theorem recover (B Q : ℕ → ℕ → A) {n r i j : ℕ}
    (hr : 1 ≤ r) (hrn : r ≤ n) (hi : i < n-1) (hj : j < n-1) :
    H B Q n (i+n-r) j + H B Q n i (j+n-r) = H B Q r i j := by
  unfold H
  simp only [ite_eq_right (not_le.mpr hj), ite_eq_right (not_le.mpr hi),
    show (n-1 ≤ i+n-r) ↔ (r-1 ≤ i) by omega,
    show (n-1 ≤ j+n-r) ↔ (r-1 ≤ j) by omega,
    show i+n-r-(n-1) = i-(r-1) by omega,
    show j+n-r-(n-1) = j-(r-1) by omega,
    neg_zero, zero_add, add_zero, sub_eq_add_neg]

theorem recoverBase (B Q : ℕ → ℕ → A) {n i j : ℕ}
    (hi : i < n-1) (hj : j < n-1) :
    H B Q n (i+n-1) j + H B Q n i (j+n-1) = B i j := by
  rw [recover B Q (by decide : 1 ≤ 1) (by omega) hi hj, one]

variable {I S : Type*} [DistribSMul S A]

/-- Finite linear combinations of independent tables with common n and r. -/
theorem weighted (s : Finset I) (a : I → S) (B Q : I → ℕ → ℕ → A)
    {n r i j : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) (hi : i < n-1) (hj : j < n-1) :
    (∑ t ∈ s, a t • H (B t) (Q t) n (i+n-r) j) +
    (∑ t ∈ s, a t • H (B t) (Q t) n i (j+n-r)) =
    ∑ t ∈ s, a t • H (B t) (Q t) r i j := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [← smul_add, recover _ _ hr hrn hi hj]

/-- A linear combination over the shifts themselves. -/
theorem combine (B Q : ℕ → ℕ → A) (a : ℕ → S) {n i j : ℕ}
    (hi : i < n-1) (hj : j < n-1) :
    (∑ r ∈ Finset.Ico 1 n, a r • H B Q n (i+n-r) j) +
    (∑ r ∈ Finset.Ico 1 n, a r • H B Q n i (j+n-r)) =
    ∑ r ∈ Finset.Ico 1 n, a r • H B Q r i j := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hr
  rw [← smul_add, recover _ _ hl hu.le hi hj]

end Tables

section Polynomials

open Polynomial
variable {R : Type*} [CommRing R]

/-- Outer variable u, inner variable v. -/
def coeff (P : R[X][X]) (i j : ℕ) : R := (P.coeff i).coeff j

theorem polyH (B Q : R[X][X]) (r i j : ℕ) :
    coeff (X^(r-1) * (B+Q) - (C X)^(r-1) * Q) i j =
      H (coeff B) (coeff Q) r i j := by
  unfold coeff H
  rw [coeff_sub, coeff_sub, coeff_X_pow_mul', ← C_pow, coeff_C_mul, coeff_X_pow_mul']
  split <;> simp

noncomputable def target (R : Type*) [CommRing R] : R[X][X] :=
  (X - C X)^4 * (C X)^3 * (X - 2*C X)

noncomputable def mon (a : R) (i j : ℕ) : R[X][X] := C (C a * X^j) * X^i

theorem monCoeff (a : R) (d e i j : ℕ) :
    coeff (mon a d e) i j = if i=d ∧ j=e then a else 0 := by
  unfold coeff mon
  rw [coeff_C_mul_X_pow]
  split <;> simp_all

theorem expand :
    target R = mon 1 5 3 - mon 6 4 4 + mon 14 3 5 - mon 16 2 6 + mon 9 1 7 - mon 2 0 8 := by
  simp only [target, mon, map_mul, map_pow, map_ofNat, map_one]
  ring

theorem coeffAdd (P Q : R[X][X]) (i j : ℕ) : coeff (P+Q) i j = coeff P i j + coeff Q i j := by
  simp [coeff]

theorem coeffSub (P Q : R[X][X]) (i j : ℕ) : coeff (P-Q) i j = coeff P i j - coeff Q i j := by
  simp [coeff]

theorem entries : coeff (target R) 7 1 = 0 ∧ coeff (target R) 3 5 = 14 := by
  rw [expand]
  simp [coeffAdd, coeffSub, monCoeff]

theorem below {i j : ℕ} (h : i+j < 8) : coeff (target R) i j = 0 := by
  rw [expand]
  simp only [coeffAdd, coeffSub, monCoeff]
  repeat
    first
    | rw [ite_eq_right (by omega)]
    | rw [sub_zero]
    | rw [add_zero]

end Polynomials

abbrev K := ZMod 5

theorem pair : coeff (target K) 7 1 + coeff (target K) 3 5 = -1 := by
  rw [entries.1, entries.2]
  decide

theorem forced (B Q : ℕ → ℕ → K)
    (hu : H B Q 5 7 1 = coeff (target K) 7 1)
    (hv : H B Q 5 3 5 = coeff (target K) 3 5) : B 3 1 = -1 := by
  have hh : H B Q 5 7 1 + H B Q 5 3 5 = B 3 1 :=
    recoverBase B Q (n := 5) (i := 3) (j := 1) (by decide) (by decide)
  rw [← hh, hu, hv, pair]

/-- For an arbitrary weighted list, these two projected target entries
alone force the indicated coefficient in the weighted B table. -/
theorem weightedForced {I : Type*} (s : Finset I) (a : I → K) (B Q : I → ℕ → ℕ → K)
    (hu : (∑ t ∈ s, a t * H (B t) (Q t) 5 7 1) = coeff (target K) 7 1)
    (hv : (∑ t ∈ s, a t * H (B t) (Q t) 5 3 5) = coeff (target K) 3 5) :
    (∑ t ∈ s, a t * B t 3 1) = -1 := by
  have hh : (∑ t ∈ s, a t * H (B t) (Q t) 5 7 1) +
      (∑ t ∈ s, a t * H (B t) (Q t) 5 3 5) =
      ∑ t ∈ s, a t * H (B t) (Q t) 1 3 1 :=
    weighted s a B Q (n := 5) (r := 1) (i := 3) (j := 1)
      (by decide) (by decide) (by decide) (by decide)
  simpa only [hu, hv, pair, one] using hh.symm

theorem excluded {I : Type*} (s : Finset I) (a : I → K) (B Q : I → ℕ → ℕ → K)
    (hz : (∑ t ∈ s, a t * B t 3 1) = 0) :
    ¬ ∀ i j : ℕ, i+j = 8 →
      (∑ t ∈ s, a t * H (B t) (Q t) 5 i j) = coeff (target K) i j := by
  intro h
  have hh := weightedForced s a B Q (h 7 1 rfl) (h 3 5 rfl)
  rw [hz] at hh
  exact (by decide : (0 : ZMod 5) ≠ -1) hh

/-- If the complete projection through total degree eight fits, then at (3,1)
the sum over all four divided shifts is forced for every choice of multipliers. -/
theorem divided {I : Type*} (s : Finset I) (a : I → K) (B Q : I → ℕ → ℕ → K)
    (h : ∀ i j : ℕ, i+j ≤ 8 →
      (∑ t ∈ s, a t * H (B t) (Q t) 5 i j) = coeff (target K) i j)
    (c : ℕ → K) :
    (∑ r ∈ Finset.Ico 1 5, c r * (∑ t ∈ s, a t * H (B t) (Q t) r 3 1)) = -c 1 := by
  rw [Finset.sum_eq_single_of_mem 1 (by decide : 1 ∈ Finset.Ico 1 5)]
  · simp only [one, weightedForced s a B Q (h 7 1 (by decide)) (h 3 5 (by decide)), mul_neg, mul_one]
  · intro r hr hr₁
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hr
    have hh : (∑ t ∈ s, a t * H (B t) (Q t) 5 (3+5-r) 1) +
        (∑ t ∈ s, a t * H (B t) (Q t) 5 3 (1+5-r)) =
        ∑ t ∈ s, a t * H (B t) (Q t) r 3 1 :=
      weighted s a B Q (n := 5) (r := r) (i := 3) (j := 1)
        hl hu.le (by decide) (by decide)
    rw [← hh, h _ _ (by omega), h _ _ (by omega),
      below (by omega), below (by omega), add_zero, mul_zero]

theorem noDivided {I : Type*} (s : Finset I) (a : I → K) (B Q : I → ℕ → ℕ → K)
    (c : ℕ → K) (hc : c 1 ≠ 0)
    (hz : (∑ r ∈ Finset.Ico 1 5, c r * (∑ t ∈ s, a t * H (B t) (Q t) r 3 1)) = 0) :
    ¬ ∀ i j : ℕ, i+j ≤ 8 →
      (∑ t ∈ s, a t * H (B t) (Q t) 5 i j) = coeff (target K) i j := by
  intro h
  exact hc (neg_eq_zero.mp ((divided s a B Q h c).symm.trans hz))

end Burnside.DividedShift

end Burnside5
