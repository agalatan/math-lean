-- codex-2f29. An actual finite permutation pair violating [W,E] under partial laws.
import Small
import PairTest

namespace Small.Pair
open Burnside5.Burnside Burnside5.Burnside.TwistTwoResidualAndQuotients
open Fifth.Kernel
abbrev Col := Vector (ZMod 5) 12
abbrev Ω := Fin 5 × Col
abbrev P := Equiv.Perm Ω

def X : P where
  toFun p := (p.1+1,p.2)
  invFun p := (p.1-1,p.2)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

def m (i : Fin 5) : M := 1 + gen i.val
def b (i : Fin 5) : M := toM (inv i.val)
theorem mb (i : Fin 5) : b i = m i ^ 4 := by
  simp only [m,b,inv,A,mul_eq,cache_eq,show (4 : ℕ) = 2+2 by decide,pow_add,pow_two]

/-- Force eager evaluation for iterated products of matrices and column vectors. -/
def toF (v : Col) (i : Fin 12) := v[i.val]

theorem inj : Function.Injective toF := by
  intro u v e
  ext i hi
  exact congrFun e ⟨i,hi⟩

def applyM (a : M) (v : Col) : Col := Vector.ofFn (a.mulVec (toF v))

theorem apply_eq (a : M) (v : Col) : toF (applyM a v) = a.mulVec (toF v) := by
  funext i
  simp [toF,applyM]

def Y : P where
  toFun p := (p.1,applyM (m p.1) p.2)
  invFun p := (p.1,applyM (b p.1) p.2)
  left_inv := by
    rintro ⟨i,v⟩
    have e : m i ^ 5 = 1 := (mat_basic i).1
    apply congrArg (Prod.mk i)
    apply inj
    simp only [apply_eq,Matrix.mulVec_mulVec,mb,← pow_succ,e,Matrix.one_mulVec]
  right_inv := by
    rintro ⟨i,v⟩
    have e : m i ^ 5 = 1 := (mat_basic i).1
    apply congrArg (Prod.mk i)
    apply inj
    simp only [apply_eq,Matrix.mulVec_mulVec,mb,← pow_succ',e,Matrix.one_mulVec]

theorem powers : X ^ 5 = 1 ∧ Y ^ 5 = 1 := by
  constructor
  · apply Equiv.Perm.ext
    rintro ⟨i,v⟩
    change (i+1+1+1+1+1,v) = (i,v)
    fin_cases i <;> rfl
  · apply Equiv.Perm.ext
    rintro ⟨i,v⟩
    change (i,applyM (m i) (applyM (m i) (applyM (m i)
      (applyM (m i) (applyM (m i) v))))) = (i,v)
    have e : m i ^ 5 = 1 := (mat_basic i).1
    simp only [show (5:ℕ) = 4+1 by rfl,pow_succ',pow_zero,mul_one] at e
    apply congrArg (Prod.mk i)
    apply inj
    simp only [apply_eq,Matrix.mulVec_mulVec,e,Matrix.one_mulVec]

theorem twist : TwistTest Y X 2 := by
  have law (i : Fin 5) : Commute (m i) (m (i+1) * (m i)^2 * b (i+1+1)) := by
    have t : ∀ j : Fin 5, m (j+1) = 1 + gen (j.val+1) ∧ m (j+1+1) = 1 + gen (j.val+2) := by
      intro j
      fin_cases j <;> exact ⟨rfl,rfl⟩
    rw [mb,(t i).1,(t i).2]
    exact (mat_basic i).2
  unfold TwistTest Commute SemiconjBy
  rw [zpow_ofNat,pow_two,pow_two]
  apply Equiv.Perm.ext
  rintro ⟨i,v⟩
  let z := cj Y X * (Y*Y) * (cj Y (X*X))⁻¹
  have zact (w : Col) : z (i,w) =
      (i,applyM (m (i+1) * (m i)^2 * b (i+1+1)) w) := by
    simp only [z,cj,Equiv.Perm.mul_apply,mul_inv_rev,inv_inv]
    simp [X,Y]
    apply inj
    simp only [apply_eq,Matrix.mulVec_mulVec,pow_two,mul_assoc]
  change Y (z (i,v)) = z (i,applyM (m i) v)
  rw [zact,zact]
  simp only [Y,Equiv.coe_fn_mk,Prod.mk.injEq,true_and]
  apply inj
  simp only [apply_eq,Matrix.mulVec_mulVec,(law i).eq]

def unitVec (j : Fin 12) : Col := Vector.ofFn fun i => if i = j then 1 else 0
def W := FortyTwo.word X Y
def E := checkedWord X Y ""

theorem failure : ¬ Commute (FortyTwo.word X Y) (checkedWord X Y "") := by
  have deltaW : ((W*E) (0,unitVec 0)).2[11] - ((E*W) (0,unitVec 0)).2[11] = 3 := by
    native_decide
  intro com
  have e : W*E = E*W := com.eq
  rw [e,sub_self] at deltaW
  exact (by decide : (0 : ZMod 5) ≠ 3) deltaW

theorem bad_mixed : (Y * X)^5 ≠ 1 := by
  have t : (((Y * X)^5) (0,unitVec 10)).2[11] ≠ 0 := by native_decide
  intro e
  rw [e] at t
  exact t rfl

#print axioms mb
#print axioms inj
#print axioms apply_eq
#print axioms powers
#print axioms twist
#print axioms failure
#print axioms bad_mixed

end Small.Pair
