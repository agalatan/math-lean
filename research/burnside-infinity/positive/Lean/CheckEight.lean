-- codex-2f29
import FastJet
namespace Frontier.Jet
theorem checks : fast 1 8 = true := by native_decide
theorem small_five (w : W) (h : len w ≤ 8) : act w ^ 5 = 1 := by
  apply ok
  have t := checks
  rw [fast_eq] at t
  simpa only [mul_one] using tree_ok 8 1 t w h
#print axioms small_five
end Frontier.Jet
