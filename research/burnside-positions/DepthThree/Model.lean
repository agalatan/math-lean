-- codex-2f29. Explicit models testing the actual depth-three words.
import Flat
import ThreeResidual

namespace Burnside5.Burnside.Cover
open InnerMatches

def X (l : K) : W := ⟨1,fun i => if i = 0 then ⟨-l,-l,0,0⟩ else 1⟩
def Y (l : K) : W := ⟨0,fun i => if i = 0 then ⟨1,0,0,0⟩ else
  if (if l = 0 then i = 2 ∨ i = 3 else i = 1) then ⟨0,1,0,0⟩ else 1⟩

def obs (l : K) (w : W) (i : K) := if l = 0 then (w.r i).d else (w.r i).c

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem samples : ∀ l : K, ∀ j : Fin 2,
    obs l (third (X l) (Y l) j.val) 0 ≠ obs l (third (X l) (Y l) j.val) 2 := by decide +kernel

theorem bad (l : K) (j : Fin 2) : ¬ Flat l (third (X l) (Y l) j.val) := by
  intro f
  apply samples l j
  unfold obs
  split
  next h => exact ((f.2 2).2.2.2 h).2.symm
  next => exact (f.2 2).2.2.1.symm

abbrev F := FreeGroup Bool
def x : F := FreeGroup.of false
def y : F := FreeGroup.of true
def model (l : K) : F →* W := FreeGroup.lift fun b => cond b (Y l) (X l)
def char (u v : K) : F →* Multiplicative K :=
  FreeGroup.lift fun b => Multiplicative.ofAdd (cond b v u)
def ex (w : F) := (char 1 0 w).toAdd
def ey (w : F) := (char 0 1 w).toAdd

theorem data (l : K) (w : F) :
    (model l w).s = ex w ∧
    S (A (model l w)) = ey w - l * ex w ∧
    S (B (model l w)) = (if l = 0 then 2 else 1) * (ey w - l * ex w) ∧
    (l = 0 → Good (model l w)) := by
  induction w using FreeGroup.induction_on with
  | one =>
    simp only [model,ex,ey,map_one]
    exact ⟨rfl,by change (0:K)+0+0+0+0=0-l*0;ring,
      by change (0:K)+0+0+0+0=_*(0-l*0);ring,
      fun _ => ⟨fun _ => (add_zero 0).symm,by decide⟩⟩
  | of b =>
    simp only [model,ex,ey,char,FreeGroup.lift_apply_of,Good]
    revert l b
    decide +kernel
  | inv_of b ih =>
    clear ih
    simp only [model,ex,ey,char,map_inv,FreeGroup.lift_apply_of,Good]
    revert l b
    decide +kernel
  | mul u v ih ik =>
    have e : ex (u*v) = ex u + ex v := by rw [ex,map_mul]; rfl
    have d : ey (u*v) = ey u + ey v := by rw [ey,map_mul]; rfl
    rw [map_mul,Asum,Bsum,e,d,ih.2.1,ik.2.1,ih.2.2.1,ik.2.2.1]
    exact ⟨congrArg₂ (·+·) ih.1 ik.1,by ring,by ring,fun h => (ih.2.2.2 h).mul (ik.2.2.2 h)⟩

#print axioms samples
#print axioms bad
#print axioms data
end Burnside5.Burnside.Cover
