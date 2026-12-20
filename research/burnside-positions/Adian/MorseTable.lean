-- codex-2f29. Check only a 16-letter equality in the re-marked generators.
import Morse

namespace Burnside5.Burnside.Morse
open PC Free Subgroup Residual

private def loops : ℕ → W × W
  | 0 => ([1], [1,3,3,3,3])
  | n + 1 => let (a,b) := loops n; (pcMul a b, pcMul b a)

-- This is the only new native check. It concerns ordinary lists of indices.
theorem table : (loops 4).1 = (loops 4).2 := by native_decide

variable {G : Type} [Group G]

private theorem marked (h : Five G) {a b : G} (m : Good G (a*b) a) :
    (stage a b 5).1 = (stage a b 5).2 := by
  obtain ⟨g,ab,ga,_,_,e⟩ := m
  have t := e 2 1 (by decide)
  rw [show entry 2 1 = [3] by decide +kernel,show value g [3] = g 3 by simp [value]] at t
  have s (n : ℕ) :
      (value g (loops n).1, value g (loops n).2) = stage (a*b) (b*a) n := by
    induction n with
    | zero =>
      have it : g 3 * (g 3 * (g 3 * g 3)) = (g 3)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using h (g 3)
      change (value g [1], value g [1,3,3,3,3]) = (a*b,b*a)
      simp only [vcons,show value g [] = 1 from rfl, mul_one]
      rw [it,← t,ab,ga]
      unfold cm cj
      congr 1
      group
    | succ n ih =>
      rw [stage,← ih,loops]
      simp only [pcMul_ok h e]
  rw [show 5 = (4:ℕ)+1 from rfl,step,← s]
  exact congrArg (value g) table

theorem finite_mark (stepPC : Step) (h : Five G) [Finite G] (a b : G) :
    (stage a b 5).1 = (stage a b 5).2 :=
  marked h (Good.of_finite stepPC G h (a*b) a)

#print axioms table
#print axioms finite_mark
end Burnside5.Burnside.Morse
