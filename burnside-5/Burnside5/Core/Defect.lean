-- Burnside5/Core/Defect.lean
import Std

/-! Exact checks for the two-bracket error. The matrix elimination producing
the four-parameter form is outside Lean. -/
namespace Burnside.Defect

def entries (a b c d : Nat) : List Nat :=
  [(3*c+d)%5, (1+3*b+2*c+3*d)%5, (4*a+4*b+c+4*d)%5,
   (1+b+3*c+4*d)%5, (1+4*b+c+3*d)%5, (2+4*a+2*b+c+3*d)%5,
   a,b,(4+4*c+2*d)%5,c,d]

def nz (a b c d : Nat) : Nat :=
  ((entries a b c d).filter fun i => i != 0).length

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem minimal : ∀ a b c d : Fin 5, 5 ≤ nz a.val b.val c.val d.val := by
  decide +kernel

theorem sharp : entries 0 2 0 3 = [3,1,0,0,3,0,0,2,0,0,3] ∧ nz 0 2 0 3 = 5 := by
  decide +kernel

/-! A binary bracket stands for the associative polynomial A B - B A.
For homogeneous terms, a specified word has exactly one cut in each product. -/
inductive Tree where
 | gen : Bool → Tree
 | br : Tree → Tree → Tree

open Tree
def wt : Tree → Nat
 | gen _ => 1
 | br a b => wt a + wt b

def coeff : Tree → List Bool → Int
 | gen i, w => if w = [i] then 1 else 0
 | br a b, w => coeff a (w.take (wt a)) * coeff b (w.drop (wt a)) -
                 coeff b (w.take (wt b)) * coeff a (w.drop (wt b))

def X := gen false
def Y := gen true
def C := br X Y
def D := br X C
def E := br C Y
def H := br X E
def J := br X H
def sample := [true,false,false,false,false,true,false,true,false,true,true,false,true]
def part (r : Tree) := coeff (br C r) sample
def vAt :=
  -2 * part (br C (br C (br C (br C D)))) +
  part (br C (br C (br C J))) -
  2 * part (br C (br (br C H) D)) +
  2 * part (br C (br (br E D) D)) -
  2 * part (br (br (br C D) D) E)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem v_value : vAt = 2 := by decide +kernel

theorem obstruction (u : List Bool → Int) :
    coeff X (sample.take 1) * u (sample.drop 1)
    - u (sample.take 12) * coeff X (sample.drop 12) + vAt = 2 := by
  have h : coeff X (sample.take 1) = 0 := by decide
  have k : coeff X (sample.drop 12) = 0 := by decide
  simp only [h,k,Int.zero_mul,Int.mul_zero,Int.sub_zero,Int.zero_add,v_value]

end Burnside.Defect
#print axioms Burnside.Defect.minimal
#print axioms Burnside.Defect.sharp
#print axioms Burnside.Defect.obstruction
