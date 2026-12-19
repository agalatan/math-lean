-- burnside-5/Burnside5/Transport/WProducts.lean
import Burnside5.Transport.WCheck

namespace Burnside.Transport

/-- Literal transporter defect, with uppercase inverse letters. -/
def letters84 :=
  "YxyXYXyxYxyxxYXyxYxyXYXyyxYYxyxYXyXYxyXXYXyXYxyxYXyyxYxyxYXXyXYXXyXXYxyXYXXyXXYXyXXY"

set_option maxRecDepth 8192 in
theorem length84 : letters84.toList.length = 84 ∧
    Short.valid (letters84.toList ++ letters84.toList) = true := by
  constructor <;> rfl

variable {G : Type} [Group G]

def defect (x y : G) : G := cj (prev x y) (short x y) * (W (prev x y) x)⁻¹

set_option maxRecDepth 8192 in
theorem literal (x y : G) :
    (letters84.toList.map (Short.letter x y)).prod = defect x y := by
  let g : ℕ → G := fun n => if n = 1 then x else y
  have e : letters84.toList.map (Short.letter x y) = Direct.target.map (Direct.decode g) := by rfl
  rw [e, Direct.expansion]
  rfl

theorem map_defect {H : Type} [Group H] (f : G →* H) (x y : G) :
    f (defect x y) = defect (f x) (f y) := by
  simp only [defect, short, prev, W, cj, map_mul, map_inv]

def powerTarget := defect (FreeGroup.of false) (FreeGroup.of true)

theorem free_W_products : Finite Free.B ↔
    ∃ l : List (FreeGroup Bool), Power42.powers l = powerTarget := by
  rw [free_W, ← mul_inv_eq_one]
  change defect (Free.π (FreeGroup.of false)) (Free.π (FreeGroup.of true)) = 1 ↔
    powerTarget ∈ Power42.finiteProducts (FreeGroup Bool)
  rw [← map_defect, Power42.eq_relations]
  exact QuotientGroup.eq_one_iff _

end Burnside.Transport

#print axioms Burnside.Transport.literal
#print axioms Burnside.Transport.free_W_products
