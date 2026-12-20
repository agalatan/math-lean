import Cells

/-! The degree-eight test for an arbitrary arithmetic step and a common power.
In a step s, p = s / 5 is the first coordinate and q = s % 5 the second.
The model is the explicit exponent-five group of Model.lean. -/
namespace Burnside5.Burnside.J2Grid
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

def weightedLine {G : Type*} [Group G] (a b : G) (s : Idx) (m : Fin 5) : G :=
  cell a b 0 ^ m.val * cell a b s ^ m.val * cell a b (progression 2 s) ^ m.val *
  cell a b (progression 3 s) ^ m.val * cell a b (progression 4 s) ^ m.val

def degreeEight (s : Idx) (m : Fin 5) : ZMod 5 :=
  let p : ZMod 5 := (s.val / 5 : ℕ)
  let q : ZMod 5 := (s.val % 5 : ℕ)
  let k : ZMod 5 := m.val
  2*k*p*q^2*(p+q+k)

private def table : List M := [
  ⟨0, 0, 1, 4, 0, 2, 4, 1, 0, 0, 2, 1, 1, 4, 4, 0, 0, 2, 1, 2, 3, 2, 4, 4, 3, 2, 1, 1, 3, 0, 0⟩,
  ⟨0, 0, 1, 4, 0, 2, 3, 3, 4, 0, 0, 1, 3, 1, 0, 2, 0, 0, 0, 0, 3, 1, 0, 3, 0, 4, 2, 2, 1, 4, 1⟩,
  ⟨0, 0, 1, 4, 0, 2, 2, 0, 3, 0, 3, 1, 1, 3, 3, 2, 4, 0, 1, 4, 0, 0, 3, 1, 4, 1, 2, 4, 4, 1, 4⟩,
  ⟨0, 0, 1, 4, 0, 2, 1, 2, 2, 0, 1, 1, 0, 0, 3, 0, 2, 2, 4, 4, 4, 4, 3, 3, 0, 2, 0, 1, 4, 0, 0⟩,
  ⟨0, 0, 1, 4, 0, 2, 0, 4, 1, 0, 4, 1, 0, 2, 0, 1, 4, 1, 4, 0, 0, 3, 0, 4, 3, 1, 0, 2, 3, 0, 0⟩,
  ⟨0, 0, 1, 4, 0, 2, 0, 4, 1, 0, 4, 1, 0, 2, 0, 1, 4, 1, 4, 0, 0, 3, 0, 4, 3, 1, 0, 2, 0, 0, 0⟩,
  ⟨0, 0, 1, 4, 0, 2, 4, 1, 0, 0, 2, 1, 1, 4, 4, 0, 0, 1, 0, 4, 2, 2, 4, 4, 0, 1, 3, 0, 1, 0, 0⟩,
  ⟨0, 0, 1, 4, 0, 2, 3, 3, 4, 0, 0, 1, 3, 1, 0, 2, 0, 3, 3, 4, 1, 1, 0, 3, 4, 3, 2, 1, 0, 0, 4⟩,
  ⟨0, 0, 1, 4, 0, 2, 2, 0, 3, 0, 3, 1, 1, 3, 3, 2, 4, 2, 3, 0, 2, 0, 3, 1, 0, 1, 1, 4, 4, 4, 1⟩,
  ⟨0, 0, 1, 4, 0, 2, 1, 2, 2, 0, 1, 1, 0, 0, 3, 0, 2, 3, 0, 2, 0, 4, 3, 3, 3, 4, 4, 3, 0, 1, 0⟩,
  ⟨0, 0, 1, 4, 0, 2, 1, 2, 2, 0, 1, 1, 0, 0, 3, 0, 2, 3, 0, 2, 0, 4, 3, 3, 3, 4, 4, 3, 2, 1, 3⟩,
  ⟨0, 0, 1, 4, 0, 2, 0, 4, 1, 0, 4, 1, 0, 2, 0, 1, 4, 0, 3, 2, 4, 3, 0, 4, 0, 4, 1, 0, 1, 4, 4⟩,
  ⟨0, 0, 1, 4, 0, 2, 4, 1, 0, 0, 2, 1, 1, 4, 4, 0, 0, 4, 3, 3, 0, 2, 4, 4, 4, 3, 1, 2, 1, 4, 3⟩,
  ⟨0, 0, 1, 4, 0, 2, 3, 3, 4, 0, 0, 1, 3, 1, 0, 2, 0, 0, 0, 0, 3, 1, 0, 3, 0, 0, 3, 3, 4, 0, 2⟩,
  ⟨0, 0, 1, 4, 0, 2, 2, 0, 3, 0, 3, 1, 1, 3, 3, 2, 4, 3, 4, 3, 3, 0, 3, 1, 3, 4, 1, 2, 2, 1, 3⟩,
  ⟨0, 0, 1, 4, 0, 2, 2, 0, 3, 0, 3, 1, 1, 3, 3, 2, 4, 3, 4, 3, 3, 0, 3, 1, 3, 4, 1, 2, 4, 1, 4⟩,
  ⟨0, 0, 1, 4, 0, 2, 1, 2, 2, 0, 1, 1, 0, 0, 3, 0, 2, 2, 4, 4, 4, 4, 3, 3, 0, 1, 4, 0, 1, 4, 3⟩,
  ⟨0, 0, 1, 4, 0, 2, 0, 4, 1, 0, 4, 1, 0, 2, 0, 1, 4, 3, 1, 1, 2, 3, 0, 4, 4, 4, 2, 0, 2, 1, 1⟩,
  ⟨0, 0, 1, 4, 0, 2, 4, 1, 0, 0, 2, 1, 1, 4, 4, 0, 0, 1, 0, 4, 2, 2, 4, 4, 0, 2, 4, 1, 4, 1, 3⟩,
  ⟨0, 0, 1, 4, 0, 2, 3, 3, 4, 0, 0, 1, 3, 1, 0, 2, 0, 1, 1, 3, 4, 1, 0, 3, 3, 4, 4, 2, 4, 3, 4⟩,
  ⟨0, 0, 1, 4, 0, 2, 3, 3, 4, 0, 0, 1, 3, 1, 0, 2, 0, 1, 1, 3, 4, 1, 0, 3, 3, 4, 4, 2, 1, 3, 3⟩,
  ⟨0, 0, 1, 4, 0, 2, 2, 0, 3, 0, 3, 1, 1, 3, 3, 2, 4, 2, 3, 0, 2, 0, 3, 1, 0, 0, 0, 3, 1, 3, 2⟩,
  ⟨0, 0, 1, 4, 0, 2, 1, 2, 2, 0, 1, 1, 0, 0, 3, 0, 2, 0, 2, 3, 2, 4, 3, 3, 4, 4, 3, 3, 3, 4, 3⟩,
  ⟨0, 0, 1, 4, 0, 2, 0, 4, 1, 0, 4, 1, 0, 2, 0, 1, 4, 0, 3, 2, 4, 3, 0, 4, 0, 0, 2, 1, 4, 0, 4⟩,
  ⟨0, 0, 1, 4, 0, 2, 4, 1, 0, 0, 2, 1, 1, 4, 4, 0, 0, 2, 1, 2, 3, 2, 4, 4, 3, 2, 1, 1, 1, 0, 3⟩]

private def cached (s : Idx) := table[s.val]?.getD (1:M)
private theorem marks : ∀ s : Idx, cell genA genB s = cached s := by decide +kernel

/-- This single coefficient rules out every off-axis step except p+q+m=0. -/
theorem degreeEight_eq : ∀ (s : Idx) (m : Fin 5),
    (weightedLine genA genB s m).YYXYYXYX = degreeEight s m := by
  simp only [weightedLine, marks]
  decide +kernel

theorem weighted_necessary (s : Idx) (m : Fin 5)
    (h : weightedLine Free.x Free.y s m = 1) : degreeEight s m = 0 := by
  have e : weightedLine genA genB s m = 1 := by
    simpa only [weightedLine, cell, map_one, map_mul, map_inv, map_pow, Free.lift_x, Free.lift_y]
      using congrArg (Free.lift expFive genA genB) h
  rw [← degreeEight_eq, e]
  rfl

/-- Among nonzero common powers of the five J₂ factors, only the original can vanish. -/
theorem only_one (m : Fin 5) (ne : m ≠ 0)
    (e : weightedLine Free.x Free.y 8 m = 1) : m = 1 := by
  exact (by decide : ∀ j : Fin 5, j ≠ 0 → degreeEight 8 j = 0 → j = 1)
    m ne (weighted_necessary 8 m e)

theorem other_powers_ne : weightedLine Free.x Free.y 8 2 ≠ 1 ∧
    weightedLine Free.x Free.y 8 3 ≠ 1 ∧ weightedLine Free.x Free.y 8 4 ≠ 1 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact (by decide : (2 : Fin 5) ≠ 1) (only_one 2 (by decide) h)
  · exact (by decide : (3 : Fin 5) ≠ 1) (only_one 3 (by decide) h)
  · exact (by decide : (4 : Fin 5) ≠ 1) (only_one 4 (by decide) h)

#print axioms other_powers_ne
#print axioms degreeEight_eq
#print axioms weighted_necessary
#print axioms only_one
end Burnside5.Burnside.J2Grid
