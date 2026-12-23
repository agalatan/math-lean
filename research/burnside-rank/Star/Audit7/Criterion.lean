-- codex-2f29
import Audit7.Short
import Burnside5.Core.PCStep

namespace Wheel125.Row
open Wheel125.One Wheel125.Polygon Wheel125.DirectStar BurnsideFrontier Burnside5.Burnside

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem entries :
    PC.entry 2 1 = [3] ∧ PC.entry 3 2 = [5] ∧ PC.entry 5 1 = [7] ∧
    PC.entry 7 1 = [9] ∧ PC.entry 9 1 = [11] ∧ PC.entry 11 9 = [] := by
  decide +kernel

theorem on_table {G : Type} [Group G] {q t : G} (e : PC.Good G q t) :
    row q t = 1 := by
  obtain ⟨g,rfl,rfl,_,_,m⟩ := e
  obtain ⟨e3,e5,e7,e9,e11,e0⟩ := entries
  have one (i j k : ℕ) (lt : j < i) (d : PC.entry i j = [k]) :
      comm (g i) (g j) = g k := by
    have r := m i j lt
    rw [d] at r
    simpa only [cm,cj,One.comm,mul_assoc,PC.value,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one] using r
  have r := m 11 9 (by decide)
  rw [e0] at r
  unfold row x11 x9 x7 x5 x3
  rw [one 2 1 3 (by decide) e3,one 3 2 5 (by decide) e5,one 5 1 7 (by decide) e7,
    one 7 1 9 (by decide) e9,one 9 1 11 (by decide) e11]
  simpa only [cm,cj,One.comm,mul_assoc,PC.value,List.map_nil,List.prod_nil] using r

theorem finite_row {G : Type} [Group G] [Finite G] (h : IsExponentFive G) (q t : G) :
    row q t = 1 := on_table (PC.Good.of_finite PC.step G h q t)

theorem infinite_of_failure (n : row x y ≠ 1) : Burnside25Infinite := by
  rw [burnside25Infinite_iff_not_finite]
  intro i
  exact n (finite_row burnside25_exponent_five x y)

theorem criterion (j : Join) : Finite B ↔ row x y = 1 :=
  ⟨fun _f => finite_row burnside25_exponent_five x y,finite_if_join j⟩

theorem closed_criterion (c : Closed x) : Finite B ↔ row x y = 1 :=
  criterion (join_of_closed c)

#print axioms entries
#print axioms on_table
#print axioms finite_row
#print axioms infinite_of_failure
#print axioms criterion
#print axioms closed_criterion
end Wheel125.Row
