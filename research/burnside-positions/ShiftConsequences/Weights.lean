-- codex-2f29. The sole bracket of weight seven in the class-two calculation.
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Tactic.Abel

namespace ThreeShifts

/-- Write uᵢ = Dⁱu and fᵢⱼ = [uᵢ,uⱼ]. The six recurrence hypotheses
are the expansion of D on brackets, using D⁴u=0. Only D⁴f₀₁=0
and exponent five on f₂₃ are needed in addition. -/
theorem top_bracket {L : Type*} [AddCommGroup L] (D : L →+ L)
    (f01 f02 f03 f12 f13 f23 : L)
    (d01 : D f01 = f02 + f12)
    (d02 : D f02 = f12 + f03 + f13)
    (d03 : D f03 = f13)
    (d12 : D f12 = f13 + f23)
    (d13 : D f13 = f23)
    (d23 : D f23 = 0)
    (nil : D (D (D (D f01))) = 0) (five : 5 • f23 = 0) : f23 = 0 := by
  have two : f23 + f23 = 0 := by
    calc
      _ = D (D (D (D f01))) := by
        simp only [map_add,map_zero,d01,d02,d03,d12,d13,d23]
        abel
      _ = 0 := nil
  calc
    _ = 5 • f23 - (f23 + f23) - (f23 + f23) := by abel
    _ = 0 := by rw [five,two,sub_zero,sub_zero]

/-- Every three-element subset of the five positions is a progression,
with one of its three points as the middle term. -/
theorem progression (i j k : Fin 5) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    i + j = k + k ∨ i + k = j + j ∨ j + k = i + i := by
  revert i j k
  decide +kernel

#print axioms top_bracket
#print axioms progression
end ThreeShifts
