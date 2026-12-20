-- codex-2f29
import Burnside5.Core.SecondFortyTwo
import FiveCommutators

/-! J₂ is a law in every finite group of exponent dividing five.
Use the actual signed letters of the grid calculation. -/
namespace Burnside5.Burnside.J2Test
open J1Half

private def indices : Letter → PC.W
  | .a => [1]
  | .b => [2]
  | .A => [1,1,1,1]
  | .B => [2,2,2,2]

-- The standard pcMul wrapper stops after 2,000,000 steps on this spelling.
-- collect_ok also applies at a larger fuel bound and preserves the value
-- even when fuel runs out. The checked result below is the empty word.
private theorem collected :
    PC.collect PC.entry 50000000 [] (ImageComm.J2.flatMap indices) = [] := by
  native_decide

private theorem read {G : Type} [Group G] (h : Five G) (g : ℕ → G) (w : Word) :
    eval (g 1) (g 2) w = PC.value g (w.flatMap indices) := by
  have inv (x : G) : x⁻¹ = x * (x * (x * x)) := by
    calc
      x⁻¹ = x⁻¹ * x^5 := by rw [h, mul_one]
      _ = _ := by simp only [pow_succ, pow_zero, one_mul, inv_mul_cancel_left, mul_assoc]
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [List.flatMap_cons, PC.vcat, ← ih]
    change val (g 1) (g 2) c * eval (g 1) (g 2) w = _
    congr 1
    cases c <;> simp [indices, PC.value, val, inv]

/-- Every finite exponent-five image kills this literal J₂. -/
theorem finite_law {G : Type} [Group G] [Finite G] (h : Five G) (x y : G) :
    eval x y ImageComm.J2 = 1 := by
  obtain ⟨g, rfl, rfl, _, _, m⟩ := PC.Good.of_finite PC.step G h x y
  have e := congrArg (PC.value g) collected
  rw [PC.collect_ok h m, List.reverse_nil, show PC.value g [] = 1 by rfl, one_mul] at e
  exact (read h g _).trans e

private theorem map_word {G H : Type*} [Group G] [Group H] (f : G →* H) (x y : G)
    (w : Word) : f (eval x y w) = eval (f x) (f y) w := by
  induction w with
  | nil => exact map_one f
  | cons c w ih =>
    change f (val x y c * eval x y w) = val (f x) (f y) c * eval (f x) (f y) w
    rw [map_mul, ih]
    cases c <;> simp [val]

/-- Every value of J₂ in an exponent-five group belongs to the finite residual. -/
theorem mem_K {G : Type} [Group G] (h : Five G) (x y : G) :
    eval x y ImageComm.J2 ∈ Residual.K G := by
  apply Residual.mem_K_iff_normal.mpr
  intro H _ _
  let f := QuotientGroup.mk' H
  have hf := Residual.five_of_surjective h f (QuotientGroup.mk'_surjective H)
  have e := finite_law hf (f x) (f y)
  rw [← map_word] at e
  exact (QuotientGroup.eq_one_iff _).mp e

/-- Nontriviality of J₂ alone would suffice. No converse is used. -/
theorem infinite_of_J2_ne (ne : eval Free.x Free.y ImageComm.J2 ≠ 1) :
    Infinite Free.B := by
  apply not_finite_iff_infinite.mp
  intro fin
  exact ne (finite_law Free.five Free.x Free.y)

/-- A witness on any pair suffices, even without generation of the ambient group. -/
theorem infinite_of_witness {G : Type*} [Group G] (h : Five G) (x y : G)
    (ne : eval x y ImageComm.J2 ≠ 1) : Infinite Free.B := by
  apply infinite_of_J2_ne
  intro e
  have he := congrArg (Free.lift h x y) e
  rw [map_word, Free.lift_x, Free.lift_y, map_one] at he
  exact ne he

#print axioms finite_law
#print axioms mem_K
#print axioms infinite_of_witness
#print axioms infinite_of_J2_ne
end Burnside5.Burnside.J2Test
