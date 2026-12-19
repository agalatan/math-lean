-- Burnside5/Core/LogChecks.lean
import Burnside5.Core.MagnusPath

namespace Burnside5

/-! A nonzero bracket and both orders of the two-factor identity at X^5 Y^5. -/
namespace Burnside.TruncLog.Path

variable {α : Type*} [DecidableEq α] {n : ℕ}

theorem shift_power (w : Fin n → α) (c : α) (k : ℕ) :
    (shift w c)^k = monomial w (List.replicate k c) := by
  simp [monomial]

theorem shift_pair (w : Fin n → α) (c d : α) :
    (shift w c)^5 * (shift w d)^5 =
    monomial w (List.replicate 5 c ++ List.replicate 5 d) := by
  rw [shift_power, shift_power]
  simp [monomial, mul_assoc]

theorem p_letter (w : Fin n → α) (hn : n ≤ 14) (c : α) :
    (model w hn).p (FreeGroup.of c) = shift w c := by
  change eval w hn (FreeGroup.of c) - 1 = _
  rw [eval_letter, add_sub_cancel_left]

theorem bracket_entry (w : Fin n → α) (hn : n ≤ 14) (c d : α) :
    br ((model w hn).column (FreeGroup.of c))
      ((model w hn).column (FreeGroup.of d)) 0 (Fin.last n) =
    (if List.ofFn w = List.replicate 5 c ++ List.replicate 5 d then 1 else 0) -
    (if List.ofFn w = List.replicate 5 d ++ List.replicate 5 c then 1 else 0) := by
  let m := model w hn
  rw [Model.column, Model.column, m.br_log (m.fifth _) (m.fifth _),
    m.p_fifth, m.p_fifth, p_letter, p_letter, br, Matrix.sub_apply,
    shift_pair, shift_pair, extract, extract]

theorem column_entry (w : Fin n → α) (hn : n ≤ 14) (c : α) :
    (model w hn).column (FreeGroup.of c) 0 (Fin.last n) =
    (if List.ofFn w = List.replicate 5 c then 1 else 0) -
    (3:ℕ) • (if List.ofFn w = List.replicate 5 c ++ List.replicate 5 c then 1 else 0) := by
  rw [Model.column, Model.log, Model.p_fifth, p_letter, Matrix.sub_apply, Matrix.smul_apply,
    shift_pair, shift_power, extract, extract]

namespace Tests

def w (i : Fin 10) : Bool := decide (5 ≤ i.val)
def m := model w (by decide)
def X : FreeGroup Bool := FreeGroup.of false
def Y : FreeGroup Bool := FreeGroup.of true

theorem bracket : br (m.column X) (m.column Y) 0 (Fin.last 10) = 1 := by
  rw [m, X, Y, bracket_entry]
  decide

theorem raw : m.sumLog [X,Y] 0 (Fin.last 10) = 0 := by
  simp only [Model.sumLog, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, Matrix.add_apply, m, X, Y, column_entry]
  decide

theorem ordered : m.sumLog (adjusted [X,Y]) 0 (Fin.last 10) = 3 := by
  rw [← m.suffix_log, m.product_log, Matrix.add_apply, raw, Matrix.smul_apply]
  simp only [Model.pairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    bracket]
  decide

theorem reversed : m.sumLog (adjusted [Y,X]) 0 (Fin.last 10) = 2 := by
  rw [← m.suffix_log, m.product_log, Matrix.add_apply, Matrix.smul_apply]
  simp only [Model.pairs, Model.sumLog, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, Matrix.add_apply, m, X, Y, bracket_entry, column_entry]
  decide

end Tests
end Burnside.TruncLog.Path

end Burnside5
