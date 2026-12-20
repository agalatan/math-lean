import Model

/-! The grid uses the left commutator a b a⁻¹ b⁻¹.
A cell index i,j is encoded by 5i+j. We normalize the first cell to 0.
The two simultaneous evaluations below have exponent five by Model.expFive.
The compression of a product only needs to preserve equality. -/
namespace Burnside5.Burnside.J2Grid
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

abbrev Idx := Fin 25

def cell {G : Type*} [Group G] (a b : G) (s : Idx) : G :=
  let g := (b^(s.val / 5))⁻¹ * a * b^(s.val % 5)
  g * (a*b*a⁻¹*b⁻¹) * g⁻¹

def progression (n : ℕ) (s : Idx) : Idx :=
  ⟨5 * (n * (s.val/5) % 5) + n * (s.val%5) % 5, by omega⟩

def good (p q r s : Idx) : Bool :=
  (p.val / 5 == 0 || p.val % 5 == 0 || (p.val / 5 + p.val % 5 + 1) % 5 == 0) &&
  q == progression 2 p && r == progression 3 p && s == progression 4 p

def compress (v w : M) : ℕ :=
  v.XYY.val + 5 * (v.XYYY.val + 5 * (v.XYYXY.val + 5 * (v.XYYXYX.val + 5 *
    (v.YXYYXY.val + 5 * (v.YXYYXYX.val + 5 * (v.YYXYYXYX.val + 5 *
    (w.XYYXY.val + 5 * (w.XYYXYX.val + 5 * w.YXYYXYX.val))))))))

def lprod (a b : M) (p q : Idx) : M := cell a b 0 * cell a b p * cell a b q
def rprod (a b : M) (r s : Idx) : M := (cell a b s)⁻¹ * (cell a b r)⁻¹
def lhs (p q : Idx) := compress (lprod genA genB p q) (lprod genB genA p q)
def rhs (r s : Idx) := compress (rprod genA genB r s) (rprod genB genA r s)

def check (p q r s : Idx) := lhs p q != rhs r s || good p q r s

theorem admissible {p q r s : Idx}
    (h : let P := cell Free.x Free.y
         P 0 * P p * P q * P r * P s = 1) : lhs p q = rhs r s := by
  dsimp only at h
  rw [mul_assoc (_ * _ * _) _ _, ← eq_inv_iff_mul_eq_one, mul_inv_rev] at h
  have e (a b : M) : lprod a b p q = rprod a b r s := by
    simpa only [lprod, rprod, cell, map_mul, map_inv, map_pow, Free.lift_x, Free.lift_y]
      using congrArg (Free.lift expFive a b) h
  exact congrArg₂ compress (e genA genB) (e genB genA)

end Burnside5.Burnside.J2Grid
