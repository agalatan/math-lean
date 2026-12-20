import Classification

/-! No loss of generality in fixing the first conjugate at (0,0). -/
namespace Burnside5.Burnside.J2Grid
open Free
set_option maxHeartbeats 1500000

def plus (s t : Idx) : Idx :=
  ⟨5 * ((s.val/5 + t.val/5) % 5) + (s.val%5 + t.val%5) % 5, by omega⟩
def minus (s t : Idx) : Idx :=
  ⟨5 * ((s.val/5 + 5 - t.val/5) % 5) + (s.val%5 + 5 - t.val%5) % 5, by omega⟩

def translate (s : Idx) : B →* B :=
  (MulAut.conj (y^(s.val/5))⁻¹).toMonoidHom.comp (subst (x*y^(s.val%5)) y)

private theorem addPower (i j : ℕ) : y^((i+j)%5) = y^i * y^j := by
  calc
    _ = y^((i+j)%5 + 5*((i+j)/5)) := by rw [pow_add, pow_mul _ 5, five, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div, pow_add]

theorem translate_cell (s t : Idx) : translate s (cell x y t) = cell x y (plus s t) := by
  have E : (plus s t).val / 5 = (s.val/5+t.val/5)%5 := by unfold plus; dsimp; omega
  have F : (plus s t).val % 5 = (s.val%5+t.val%5)%5 := by unfold plus; dsimp; omega
  change (y^(s.val/5))⁻¹ * (subst (x*y^(s.val%5)) y) (cell x y t) *
    ((y^(s.val/5))⁻¹)⁻¹ = _
  simp only [cell, subst, map_mul, map_inv, map_pow, lift_x, lift_y, E, F, addPower]
  group

def test (u p q r s : Idx) : B :=
  cell x y u * cell x y p * cell x y q * cell x y r * cell x y s

private theorem move (t u p q r s : Idx) :
    translate t (test u p q r s) = test (plus t u) (plus t p) (plus t q)
      (plus t r) (plus t s) := by
  simp only [test, map_mul, translate_cell]

theorem normalized (u p q r s : Idx) :
    test u p q r s = 1 ↔ test 0 (minus p u) (minus q u) (minus r u) (minus s u) = 1 := by
  have a : ∀ i j : Idx, plus (minus 0 i) j = minus j i := by decide +kernel
  have b : ∀ i j : Idx, plus i (minus j i) = j := by decide +kernel
  have c : ∀ i : Idx, plus i 0 = i ∧ minus i i = 0 := by decide +kernel
  constructor
  · intro h
    simpa only [move, map_one, a, (c u).2] using congrArg (translate (minus 0 u)) h
  · intro h
    simpa only [move, map_one, b, (c u).1] using congrArg (translate u) h

/-- All 25^5 products, including repetitions, in B(2,5). -/
theorem all_products (u p q r s : Idx) :
    test u p q r s = 1 ↔
      minus q u = progression 2 (minus p u) ∧ minus r u = progression 3 (minus p u) ∧
      minus s u = progression 4 (minus p u) ∧ remaining (minus p u) := by
  rw [normalized]
  exact classify _ _ _ _

#print axioms all_products
end Burnside5.Burnside.J2Grid
