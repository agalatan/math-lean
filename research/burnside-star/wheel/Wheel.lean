-- codex-2f29
import Pairing
import Substitution
namespace Burnside5.Burnside.Last.Wheel
open PC Subgroup
variable {G : Type} [Group G]

private def mul (u v : W) := collect entry 40000000 u.reverse v
private def inv4 (w : W) : W := let u := mul w w; mul u u
private def next (w : W) : W :=
  mul (mul w (mul (mul [2,2,2,2] w) [2])) (inv4 w)
private def path : ℕ → W
  | 0 => [1]
  | i+1 => next (path i)

private theorem pc5 : path 5 = [1,34] := by native_decide

private theorem read {g : ℕ → G} (h : Five G) (m : Matches g entry) (n : ℕ) :
    value g (path n) = orbit (g 2) (g 1) n := by
  have prod (u v : W) : value g (mul u v) = value g u * value g v := by
    rw [mul, collect_ok h m, List.reverse_reverse]
  have fourth (x : G) : x * (x * (x * x)) = x⁻¹ := by
    apply mul_eq_one_iff_eq_inv.mp
    simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using h x
  induction n with
  | zero => simp [path, orbit, value]
  | succ n ih =>
    rw [path,orbit,step,next]
    simp only [inv4,prod,ih,vcons,show value g [] = 1 from rfl, mul_one]
    rw [fourth, mul_assoc (orbit _ _ n) (orbit _ _ n), fourth]

theorem finite_turn [Finite G] (h : Five G) (a b : G) :
    orbit b a 5 = a * z a b := by
  obtain ⟨g, rfl, rfl, _, _, m⟩ := Good.of_finite PC.step G h a b
  rw [← read h m, pc5,(chain m).2.2]
  simp [value]

#print axioms finite_turn
end Burnside5.Burnside.Last.Wheel
