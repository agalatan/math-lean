import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Recovering edge multiplicities from the base-65536 encoding. -/

namespace Wheel125

/-- Each occurrence of edge i contributes one unit at digit i. -/
def code : List ℕ → ℕ
  | [] => 0
  | i :: l => 65536 ^ i + code l

/-- Remove the units digit by deleting zeros and decrementing positive indices. -/
private def dropDec : List ℕ → List ℕ
  | [] => []
  | 0 :: l => dropDec l
  | (i + 1) :: l => i :: dropDec l

private theorem dropDec_length (l : List ℕ) : (dropDec l).length ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    cases i with
    | zero => exact Nat.le.step ih
    | succ i => exact Nat.succ_le_succ ih

private theorem dropDec_count (i : ℕ) (l : List ℕ) :
    (dropDec l).count i = l.count (i + 1) := by
  induction l with
  | nil => rfl
  | cons j l ih => cases j <;> simp [dropDec, List.count_cons, beq_iff_eq, ih]

private theorem code_split (l : List ℕ) :
    code l = l.count 0 + 65536 * code (dropDec l) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases i with
    | zero =>
      simp only [code, dropDec, List.count_cons_self, Nat.pow_zero, ih]
      omega
    | succ i =>
      simp [code, dropDec, Nat.pow_succ', Nat.mul_add, ih]
      omega

private theorem code_parts (l r : List ℕ) (hl : l.length < 65536) (hr : r.length < 65536)
    (e : code l = code r) : l.count 0 = r.count 0 ∧ code (dropDec l) = code (dropDec r) := by
  have h₁ : l.count 0 < 65536 := Nat.lt_of_le_of_lt List.count_le_length hl
  have h₂ : r.count 0 < 65536 := Nat.lt_of_le_of_lt List.count_le_length hr
  rw [code_split l, code_split r] at e
  omega

/-- Below the carry threshold, code equality determines the entire multiset. -/
theorem permOfCode (l r : List ℕ) (hl : l.length < 65536) (hr : r.length < 65536)
    (e : code l = code r) : l.Perm r := by
  refine List.perm_iff_count.mpr fun i ↦ ?_
  induction i generalizing l r with
  | zero => exact (code_parts l r hl hr e).1
  | succ i ih =>
    rw [← dropDec_count, ← dropDec_count]
    exact ih (dropDec l) (dropDec r) (Nat.lt_of_le_of_lt (dropDec_length l) hl)
      (Nat.lt_of_le_of_lt (dropDec_length r) hr) (code_parts l r hl hr e).2

/-- A matching packed code gives equal products for all commutative edge labels. -/
theorem equalCode {G : Type*} [CommMonoid G] (f : ℕ → G) (l r : List ℕ)
    (hl : l.length < 65536) (hr : r.length < 65536) (e : code l = code r) :
    (l.map f).prod = (r.map f).prod :=
  ((permOfCode l r hl hr e).map f).prod_eq

#print axioms permOfCode
#print axioms equalCode

end Wheel125
