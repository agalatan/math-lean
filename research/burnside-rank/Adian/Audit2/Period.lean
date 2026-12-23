import Audit2.Params

namespace Wheel125.Polynomial

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
theorem period (d : K) (z : Params) (x : Point) :
    run d z (run d z (run d z (run d z (run d z x)))) = x := by
  cases z
  cases x
  simp only [run,delta,Point.mk.injEq]
  repeat' apply And.intro
  all_goals grind

#print axioms period
end Wheel125.Polynomial
