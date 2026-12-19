-- codex-2f29. A degree-one wreath coordinate counts the contribution off a line.
import TwoLines
namespace Burnside5.Burnside.Cover
open InnerMatches

def pulse (s t : K) : W := ⟨s, fun i => ⟨if i = 0 then t else 0,0,0,0⟩⟩
def test (a b : K) (ycoord : Bool) : F →* W :=
  FreeGroup.lift fun j => pulse (cond j b a) (if ycoord = j then 1 else 0)
def val (z : Bool) (w : F) : K := cond z (ey w) (ex w)
def lin (a b : K) (w : F) : K := a * ex w + b * ey w

theorem pulse_data (a b : K) (z : Bool) (w : F) :
    (test a b z w).s = lin a b w ∧ S (A (test a b z w)) = val z w := by
  induction w using FreeGroup.induction_on with
  | one =>
    simp only [test,lin,val,ex,ey,map_one]
    cases z <;> change (0:K) = a*0+b*0 ∧ (0:K)+0+0+0+0 = 0 <;> simp
  | of c =>
    simp only [test,lin,val,ex,ey,char,FreeGroup.lift_apply_of]
    revert a b z c
    decide +kernel
  | inv_of c ih =>
    clear ih
    simp only [test,lin,val,ex,ey,char,map_inv,FreeGroup.lift_apply_of]
    revert a b z c
    decide +kernel
  | mul u v ih ik =>
    have e : ex (u*v) = ex u + ex v := by rw [ex,map_mul]; rfl
    have d : ey (u*v) = ey u + ey v := by rw [ey,map_mul]; rfl
    rw [map_mul,Asum,ih.2,ik.2]
    change (test a b z u).s + (test a b z v).s = _ ∧ _
    rw [ih.1,ik.1]
    simp only [lin,val,e,d]
    exact ⟨by ring,by cases z <;> rfl⟩

def contribution (a b : K) (z : Bool) (w : F) :=
  if lin a b w = 0 then 0 else val z w

theorem off (a b : K) (z : Bool) (L : List F) :
    A (test a b z (fifths L)) 0 = (L.map (contribution a b z)).sum ∧
    (test a b z (fifths L)).s = 0 := by
  induction L with
  | nil => simp only [fifths,List.map_nil,List.prod_nil,map_one,List.sum_nil]; exact ⟨rfl,rfl⟩
  | cons w t ih =>
    let f := test a b z
    have p : A ((f w)^5) 0 = contribution a b z w := by
      obtain ⟨s,v⟩ := pulse_data a b z w
      unfold contribution
      split
      next h => rw [zero_shift _ (s.trans h)]; rfl
      next h =>
        unfold A
        rw [row]
        exact (perm (A (f w)) 0 (f w).s (fun e => h (s.symm.trans e))).trans v
    change A (f (w^5 * fifths t)) 0 = contribution a b z w + (t.map _).sum ∧
      (f (w^5 * fifths t)).s = 0
    rw [map_mul,map_pow]
    change A (f w ^ 5) (0+(f (fifths t)).s) + A (f (fifths t)) 0 = _ ∧
      (f w ^ 5).s + (f (fifths t)).s = 0
    change A (f (fifths t)) 0 = _ ∧ (f (fifths t)).s = 0 at ih
    rw [ih.2,add_zero,p,ih.1,shift5,add_zero]
    exact ⟨rfl,rfl⟩

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem pulse_samples : ∀ (a b : K) (z : Bool) (j : Fin 2),
    A (third (pulse a (if z = false then 1 else 0))
      (pulse b (if z = true then 1 else 0)) j.val) 0 = 0 := by decide +kernel

theorem off_zero (a b : K) (z : Bool) (j : Fin 2) (L : List F)
    (eq : third x y j.val = fifths L) : (L.map (contribution a b z)).sum = 0 := by
  rw [← (off a b z L).1,← eq,map_third]
  simp only [test,x,y,FreeGroup.lift_apply_of,Bool.cond_true,Bool.cond_false]
  exact pulse_samples a b z j

#print axioms pulse_data
#print axioms off
#print axioms pulse_samples
#print axioms off_zero
end Burnside5.Burnside.Cover
