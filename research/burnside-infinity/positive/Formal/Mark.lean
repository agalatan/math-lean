-- codex-2f29
import Roots

namespace Six
open Frontier
set_option maxHeartbeats 1600000

theorem D_add (c d : Code) : D (c+d) = D c + D d := by
  apply LinearMap.ext
  intro v
  funext j
  change diff (c+d) v j = diff c v j + diff d v j
  simp only [diff,Pi.add_apply]
  split_ifs <;> ring

theorem D_nil (c d : Code) : D c * D d = 0 := by
  apply LinearMap.ext
  intro v
  funext j
  change diff c (diff d v) j = 0
  simp [diff]

theorem mark_zero : mark 0 = 1 := by
  have h : D 0 = 0 := by
    exact add_left_cancel (show D 0 + D 0 = D 0 + 0 by rw [← D_add,add_zero,add_zero])
  rw [mark,h,add_zero]

theorem mark_add (c d : Code) : mark (c+d) = mark c * mark d := by
  simp only [mark,D_add,mul_add,add_mul,mul_one,one_mul,D_nil,add_zero,add_assoc]

theorem mark_inj : Function.Injective mark := by
  intro c d h
  have k : D c = D d := add_left_cancel h
  funext i
  have m : ∀ j : J, diff c (Pi.single j 1) 84 = diff d (Pi.single j 1) 84 :=
    fun j ↦ congrArg (fun f : M ↦ f (Pi.single j 1) 84) k
  fin_cases i
  · simpa [diff,Pi.single_apply] using m 0
  · simpa [diff,Pi.single_apply] using m 1
  · simpa [diff,Pi.single_apply] using m 2
  · simpa [diff,Pi.single_apply] using m 3
  · simpa [diff,Pi.single_apply] using m 4
  · simpa [diff,Pi.single_apply] using m 5

def testComm (c : Code) (b : Bool) : Bool :=
  (List.finRange 103).all fun i ↦
    let e : E := Pi.single i 1
    decide (step b (mark c e) = mark c (step b e))

theorem testComm_ok {c : Code} {b : Bool} (h : testComm c b = true) :
    step b * mark c = mark c * step b := by
  apply (Pi.basisFun K J).ext
  intro i
  rw [Pi.basisFun_apply,mul_apply_eq_comp,mul_apply_eq_comp]
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))

theorem central {c : Code} (h : ∀ b, testComm c b = true) (w : W) :
    act w * mark c = mark c * act w := by
  induction w using FreeMonoid.inductionOn with
  | one => simp [act_one]
  | of b =>
    have e : act (letter b) = step b := by
      change step b * (1:M) = step b
      exact mul_one _
    rw [show act (FreeMonoid.of b) = step b from e]
    exact testComm_ok (h b)
  | mul x y hx hy =>
    rw [act_mul,mul_assoc,hx,←mul_assoc,hy,mul_assoc]
end Six
