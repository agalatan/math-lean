import Audit2.Action

namespace Wheel125.Polynomial
open BurnsideFrontier

abbrev F := FreeGroup (Fin 5)
abbrev C := Multiplicative K

def digit (i : Fin 5) : F →* C :=
  FreeGroup.lift fun j => Multiplicative.ofAdd (if j = i then 1 else 0 : K)

def weight (i : Fin 5) : K := if i = 1 ∨ i = 4 then 1 else 2

def diff (i : Fin 5) (w : F) : K :=
  (digit i w).toAdd - weight i * (s123Chi w).toAdd

def coeff (i : Fin 5) : Cost :=
  if i = 0 then ⟨2,1,0,4⟩ else
  if i = 1 then ⟨0,0,0,0⟩ else
  if i = 2 then ⟨0,1,2,1⟩ else
  if i = 3 then ⟨4,3,1,4⟩ else ⟨0,1,2,0⟩

def base (l : K) : Point := ⟨0,0,0,l⟩

def travel (u : Cost) (x : Point) : W → Point
  | [] => x
  | c::cs => travel u (step u c x) cs

theorem travelCorrect (u : Cost) (x : Point) (w : W) :
    act u (eval b25A b25B w) x = travel u x w := by
  induction w generalizing x with
  | nil => rw [eval_nil,actOne,travel]
  | cons c cs ih => rw [eval_cons,actMul,actLetter,ih,travel]

def shift (z : K) (x : Point) : Point := {x with l := z + x.l}

theorem shiftTravel (u : Cost) (x : Point) (z : K) (w : W) :
    travel u (shift z x) w = shift z (travel u x w) := by
  induction w generalizing x with
  | nil => rfl
  | cons c cs ih =>
    have h : step u c (shift z x) = shift z (step u c x) := by
      cases c <;> cases x <;> simp [step,shift,add_assoc]
    rw [travel,travel,h,ih]

def pos (j : Fin 5) : ℕ := if j = 0 then 0 else if j = 1 then 4 else j.val - 1

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
theorem table (i j : Fin 5) :
    travel (coeff i) (base 0) (net.mark (pos j)) =
      base ((if j = i then 1 else 0) - weight i * (if j = 1 then 1 else 0)) := by
  revert i j
  decide +kernel

theorem markAction (i j : Fin 5) (l : K) :
    act (coeff i) (embLevel2B25 (FreeGroup.of j)) (base l) =
      base (l + diff i (FreeGroup.of j)) := by
  have hp : ∀ a : Fin 5, pos a < 5 ∧ label (pos a) = a := by decide +kernel
  have hh := aligned (pos j) (hp j).1
  rw [(hp j).2] at hh
  have e : base l = shift l (base 0) := by simp [base,shift]
  rw [← hh,travelCorrect,e,shiftTravel,table]
  simp [diff,digit,s123Chi,base,shift]

theorem relationAction (i : Fin 5) (w : F) (l : K) :
    act (coeff i) (embLevel2B25 w) (base l) = base (l + diff i w) := by
  induction w using FreeGroup.induction_on generalizing l with
  | one => simp [actOne,diff]
  | of j => exact markAction i j l
  | inv_of j ih =>
    have he := ih (l - diff i (FreeGroup.of j))
    rw [sub_add_cancel] at he
    rw [← he,← actMul,← map_mul,mul_inv_cancel,map_one,actOne]
    simp [diff,sub_eq_add_neg,add_comm]
  | mul v w hv hw =>
    rw [map_mul,actMul,hv,hw]
    unfold diff
    simp only [map_mul,toAdd_mul]
    congr 1
    ring

/-- All five exponent residues of every ordinary relation lie on one fixed line. -/
theorem line {w : F} (h : embLevel2B25 w = 1) (i : Fin 5) :
    (digit i w).toAdd = weight i * (s123Chi w).toAdd := by
  have t := relationAction i w 0
  rw [h,actOne,zero_add] at t
  exact sub_eq_zero.mp (congrArg Point.l t.symm)

#print axioms table
#print axioms line
end Wheel125.Polynomial
