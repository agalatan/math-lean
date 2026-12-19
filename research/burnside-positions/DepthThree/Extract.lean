-- codex-2f29. The two high coefficients vanish for arbitrary output modules.
import Grid

namespace Burnside5.Burnside.Grid
open Finset
variable {M : Type*} [AddCommGroup M] [Module K M]

private theorem s5_eq (f : K → K) : (∑ i : I, f i.val) = s5 f := by
  simp [I,s5,Fin.sum_univ_succ,add_assoc]
  rfl

abbrev T := I × I × I
abbrev P := I × I

def left (a b : K) (z : T) : K := h a b z.1 * h a b z.2.1 * h a b z.2.2
def right (a b : K) (z : P) : K := h (-a) (-b) z.1 * h (-a) (-b) z.2

private theorem combine {D : Type*} [Fintype D] (u : D → M)
    (w : K → K → K) (r : K → K → D → K) (s : D → K)
    (ok : ∀ z, s5 (fun a => s5 (fun b => w a b * r a b z)) = s z) :
    (∑ i : I, ∑ j : I, w i.val j.val • ∑ z, r i.val j.val z • u z) =
      ∑ z, s z • u z := by
  simp only [Finset.smul_sum,smul_smul]
  conv =>
    lhs
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  simp only [← Finset.sum_smul]
  rw [← ok z]
  rw [← s5_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact s5_eq (fun b => w i.val b * r i.val b z)

/-- With arbitrary noncommuting factors absorbed into A and B, a grid of
25 equalities kills the coefficients of both z^5 and z^6. -/
theorem extract (A : T → M) (B : P → M)
    (grid : ∀ a b : K, (∑ z, left a b z • A z) = ∑ z, right a b z • B z)
    (six : Bool) : (∑ z, high six z.1 z.2.1 z.2.2 • A z) = 0 := by
  rw [← combine A (weight six) left _ (fun z => triple six z.1 z.2.1 z.2.2)]
  simp only [grid]
  rw [combine B (weight six) right (fun _ => 0) (fun z => pair six z.1 z.2)]
  simp

#print axioms extract
end Burnside5.Burnside.Grid
