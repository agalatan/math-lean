-- codex-2f29, #164. A sound relation test for the two twist certificates.
import TwistTwoResidualAndQuotients
import Burnside5.Core.FortyTwo
import Mathlib.Tactic.Group

namespace Fifth.Syllable
open Burnside5.Burnside Burnside5.Burnside.TwistTwoResidualAndQuotients

abbrev Word := List (ℕ × ℕ)
variable {G : Type*} [Group G]

/-- Every pair starts with a row power and ends with a shift power. -/
def eval (x y : G) (l : Word) : G := (l.map fun r ↦ y ^ r.1 * x ^ r.2).prod

def E : Word := [(4,4),(4,1),(1,4),(1,1)]
def W : Word :=
  [(4,4),(1,4),(4,2),(1,3),(4,2),(1,4),(4,4),(1,1),(4,1),
   (1,4),(4,4),(1,2),(4,3),(1,2),(4,4),(1,4),(4,1),(1,1)]

private theorem complement (h : Five G) (u : G) (i : ℕ) (hi : i ≤ 5) :
    u ^ (5 - i) = (u ^ i)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_add,Nat.sub_add_cancel hi,h]

private theorem four (h : Five G) (u : G) : u ^ 4 = u⁻¹ := by
  simpa using complement h u 1 (by decide)

private theorem three (h : Five G) (u : G) : u ^ 3 = (u ^ 2)⁻¹ :=
  complement h u 2 (by decide)

theorem eval_E (h : Five G) (x y : G) : eval x y E = cm y (cj y x) := by
  simp only [eval,E,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,four h,pow_one,cm,cj]
  group

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem eval_W (h : Five G) (x y : G) : eval x y W = FortyTwo.word x y := by
  have spell : FortyTwo.word x y = List.prod
    [y⁻¹,x⁻¹,y,x⁻¹,y⁻¹,x,x,y,x⁻¹,x⁻¹,y⁻¹,x,x,y,
     x⁻¹,y⁻¹,x⁻¹,y,x,y⁻¹,x,y,x⁻¹,y⁻¹,x⁻¹,y,x,x,
     y⁻¹,x⁻¹,x⁻¹,y,x,x,y⁻¹,x⁻¹,y,x⁻¹,y⁻¹,x,y,x] := by rfl
  rw [spell]
  simp only [eval,W,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,four h,three h,
    pow_one,pow_two,mul_inv_rev,mul_assoc]

def exponent (pos : Bool) : ℤ := if pos then 2 else -2
private def a (pos : Bool) : ℕ := if pos then 2 else 3
private def b (pos : Bool) : ℕ := if pos then 3 else 2

private theorem forward (h : Five G) (y : G) (pos : Bool) :
    y ^ a pos = y ^ exponent pos := by
  cases pos
  · change y ^ 3 = y ^ (-(2 : ℤ))
    rw [three h,zpow_neg]
    exact congrArg Inv.inv (zpow_natCast y 2).symm
  · exact (zpow_natCast y 2).symm

private theorem backward (h : Five G) (y : G) (pos : Bool) :
    y ^ b pos = (y ^ exponent pos)⁻¹ := by
  rw [← forward h]
  cases pos
  · change y ^ 2 = (y ^ 3)⁻¹
    rw [three h,inv_inv]
  · exact three h y

/-- Two reduced spellings for [y^m, z^n], with z the second term of TwistTest. -/
private def single (p : Bool) (m : ℕ) : Word :=
  [(5-m,3),(1,2),(b p,4),(4,1),(m,4),(1,1),(a p,3),(4,2)]

private def double (p : Bool) (m : ℕ) : Word :=
  [(5-m,3),(1,2),(b p,4),(4,4),(1,2),(b p,4),(4,1),
   (m,4),(1,1),(a p,3),(4,1),(1,1),(a p,3),(4,2)]

variable {x y : G} {pos : Bool} {l : Word}

private theorem single_sound (h : Five G) (ht : TwistTest y x (exponent pos))
    (m : ℕ) (hm : m ≤ 5) : eval x y (single pos m) = 1 := by
  have e := Triangle.cm_one_iff.mpr (Commute.pow_left ht m)
  rw [← e]
  simp only [eval,single,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cm,cj,
    complement h y m hm,forward h,backward h,four h,three h,pow_one]
  group

set_option maxHeartbeats 1000000 in
private theorem double_sound (h : Five G) (ht : TwistTest y x (exponent pos))
    (m : ℕ) (hm : m ≤ 5) : eval x y (double pos m) = 1 := by
  have e := Triangle.cm_one_iff.mpr (Commute.pow_pow ht m 2)
  rw [pow_two (cj y x * y ^ exponent pos * (cj y (x ^ 2))⁻¹)] at e
  rw [← e]
  simp only [eval,double,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cm,cj,
    complement h y m hm,forward h,backward h,four h,three h,pow_one]
  group

private def fifth (w : Word) := w ++ w ++ w ++ w ++ w

private theorem fifth_sound (h : Five G) (w : Word) : eval x y (fifth w) = 1 := by
  have hp := h (eval x y w)
  rw [show (5:ℕ) = 4+1 by rfl,pow_succ,pow_succ,pow_succ,pow_succ,pow_one] at hp
  simpa only [eval,fifth,List.map_append,List.prod_append] using hp

/-- Recognize only literal fifth powers and the four specified twist consequences. -/
def rel (pos : Bool) (l : Word) : Bool :=
  decide (l = fifth (l.take (l.length / 5))) ||
  decide (l = single pos 1) || decide (l = double pos 1) ||
  decide (l = single pos 2) || decide (l = double pos 2)

theorem rel_sound (h : Five G) (ht : TwistTest y x (exponent pos))
    (hr : rel pos l = true) : eval x y l = 1 := by
  simp only [rel,Bool.or_eq_true,decide_eq_true_eq] at hr
  rcases hr with (((hf|s)|d)|s)|d
  · rw [hf]
    exact fifth_sound h _
  · rw [s]
    exact single_sound h ht 1 (by decide)
  · rw [d]
    exact double_sound h ht 1 (by decide)
  · rw [s]
    exact single_sound h ht 2 (by decide)
  · rw [d]
    exact double_sound h ht 2 (by decide)

#print axioms eval_E
#print axioms eval_W
#print axioms rel_sound
end Fifth.Syllable
