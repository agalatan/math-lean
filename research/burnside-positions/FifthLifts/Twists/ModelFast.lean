-- codex-2f29, #164. The two words vanish in the model of order 3125.
import Syllable
namespace Fifth.Syllable
open Burnside5.Burnside Burnside5.Burnside.TwistTwoResidualAndQuotients

theorem closes_E : eval modelU0 modelA0 E = 1 :=
  (eval_E model3125_five modelU0 modelA0).trans
    (Triangle.cm_one_iff.mpr model3125_commute_adj)

private theorem flat_commute {x y : Model3125} (hx : x.s = 0) (hy : y.s = 0) :
    Commute x y := by
  change x * y = y * x
  apply Model3125.ext
  · funext i
    change x.v i + y.v (i + x.s) = y.v i + x.v (i + y.s)
    rw [hx,hy,add_zero,add_comm]
  · change x.s + y.s = y.s + x.s
    exact add_comm _ _

theorem closes_W : eval modelU0 modelA0 W = 1 := by
  rw [eval_W model3125_five,FortyTwo.expansion,FortyTwo.commutation]
  apply flat_commute <;> decide +kernel

#print axioms closes_E
#print axioms closes_W
end Fifth.Syllable
