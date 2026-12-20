-- codex-2f29, #167.
import SingleMark

/-! A direct obstruction to deriving any of the positive comparisons using
only the twist and fifth powers of the marked elements. -/
namespace Fifth.Kernel.RawTrap
open Burnside5.Burnside Burnside5.Burnside.TwistTwoResidualAndQuotients
abbrev P := Equiv.Perm (Fin 5)
def x : P where
  toFun := ![1,2,4,0,3]
  invFun := ![3,0,1,4,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def y : P where
  toFun := ![1,2,3,4,0]
  invFun := ![4,0,1,2,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def e : P := cm y (cj y x)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem partial_laws :
    x ^ 5 = 1 ∧ y ^ 5 = 1 ∧ e ^ 5 = 1 ∧ TwistTest y x 2 ∧
    FortyTwo.word x y = 1 ∧ ¬ Commute e (cj e (cj y x)) ∧ (x*y)^5 ≠ 1 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · ext i; fin_cases i <;> rfl
  · ext i; fin_cases i <;> rfl
  · ext i; fin_cases i <;> rfl
  · unfold TwistTest Commute SemiconjBy
    ext i; fin_cases i <;> rfl
  · ext i; fin_cases i <;> rfl
  · intro h
    have e0 := congrArg (fun z : P => z 0) h.eq
    exact (by decide : (1 : Fin 5) ≠ 2) e0
  · intro h
    have e0 := congrArg (fun z : P => z 0) h
    exact (by decide : (2 : Fin 5) ≠ 0) e0
end Fifth.Kernel.RawTrap

namespace Fifth.Kernel.RawTrap
open Burnside5.Burnside Burnside5.Burnside.TwistTwoResidualAndQuotients
theorem no_raw_implication :
    (∀ s : String, (checkedWord x y s) ^ 5 = 1 ∧
      Commute (FortyTwo.word x y) (checkedWord x y s)) ∧
      ¬ Commute (checkedWord x y "XYXYXXyyx") (checkedWord x y "XYXYXXyx") := by
  obtain ⟨_,_,h,_,w,n,_⟩ := partial_laws
  constructor
  · intro s
    constructor
    · let g := (s.toList.map (Short.letter x y)).prod
      change (g * e * g⁻¹) ^ 5 = 1
      rw [conj_pow,h,mul_one,mul_inv_cancel]
    · rw [w]
      exact Commute.one_left _
  · intro c
    apply n
    exact (two_edges x y).1.mp c

#print axioms partial_laws
#print axioms no_raw_implication

end Fifth.Kernel.RawTrap
