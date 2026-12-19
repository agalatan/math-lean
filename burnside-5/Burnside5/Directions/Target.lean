-- Burnside5/Directions/Target.lean
import Burnside5.Directions.ThreeSupports

/-! A verified recurrence for the target part of the three support certificates.
For each queried word we track its suffix coefficients, with the empty suffix
included. A negative letter uses the already updated entry for the next suffix. -/

namespace Burnside.FiniteTest
open Burnside.Positive Magnus

private theorem left_pos (i b : Bool) (g : G) (w : W) (hw : (b::w).length ≤ 12) :
    (ρ (FreeGroup.of i * g)).cf (b::w) =
      (ρ g).cf (b::w) + if b = i then (ρ g).cf w else 0 := by
  have H : (fun a => (ρ (FreeGroup.of i)).cf (b::a)) =
      fun a => (ρ (FreeGroup.of i)).cf [b] * E a := by
    funext a
    cases a with
    | nil => simp [E]
    | cons a t => simp [ρ,X,Series.trunc,E]
  rw [map_mul,Series.mul_cf _ _ hw,C,H,C_scale,one_C]
  by_cases e : b = i <;> simp [e,ρ,X,Series.trunc,E]

private theorem left_neg (i b : Bool) (g : G) (w : W) (hw : (b::w).length ≤ 12) :
    (ρ ((FreeGroup.of i)⁻¹ * g)).cf (b::w) =
      (ρ g).cf (b::w) - if b = i then (ρ ((FreeGroup.of i)⁻¹ * g)).cf w else 0 := by
  have h := left_pos i b ((FreeGroup.of i)⁻¹ * g) w hw
  rw [mul_inv_cancel_left] at h
  exact eq_sub_of_add_eq h.symm

private def row (f : W → K) : W → List K
  | [] => [f []]
  | b::w => f (b::w) :: row f w

private theorem row_head (f : W → K) (w : W) : (row f w).headD 0 = f w := by
  cases w <;> rfl

private def push (i neg : Bool) : W → List K → List K
  | [], zs => zs
  | _::_, [] => []
  | b::w, z::zs =>
    let t := push i neg w zs
    (if neg then z - (if b = i then t.headD 0 else 0)
     else z + (if b = i then zs.headD 0 else 0)) :: t

private def unitG (i neg : Bool) : G :=
  if neg then (FreeGroup.of i)⁻¹ else FreeGroup.of i

private theorem push_row (i neg : Bool) (g : G) (w : W) (hw : w.length ≤ 12) :
    push i neg w (row (ρ g).cf w) = row (ρ (unitG i neg * g)).cf w := by
  induction w with
  | nil => simp [push,row,ρ]
  | cons b w ih =>
    simp only [row,push,ih (by simp at hw;omega),row_head]
    cases neg
    · simp only [unitG,Bool.false_eq_true,↓reduceIte,left_pos i b g w hw]
    · simp only [unitG,↓reduceIte,left_neg i b g w hw]

private def run (w : W) : List Char → List K
  | [] => row E w
  | c::cs =>
    if c = 'x' then push false false w (run w cs)
    else if c = 'y' then push true false w (run w cs)
    else if c = 'X' then push false true w (run w cs)
    else push true true w (run w cs)

private theorem run_row (w : W) (hw : w.length ≤ 12) (l : List Char) :
    run w l = row (ρ ((l.map (Short.letter Xg Yg)).prod)).cf w := by
  induction l with
  | nil =>
    have h : (1:S).cf = E := funext Series.one_cf
    simp [run,h]
  | cons c cs ih =>
    simp only [run,ih,List.map_cons,List.prod_cons,Short.letter]
    split_ifs <;> exact push_row _ _ _ _ hw

private def targetEntry (w : W) : K :=
  if w.length ≤ 12 then (run w Short.letters.toList).headD 0 - E w else 0

private theorem target_entry (w : W) :
    targetEntry w = (SignedLog.aug ρ FreeBridge.target).cf w := by
  unfold targetEntry
  split
  next h =>
    rw [run_row w h,row_head,SignedLog.aug,Series.sub_cf,Series.one_cf]
    rfl
  next h => exact ((SignedLog.aug ρ FreeBridge.target).cutoff w (by omega)).symm

private def targetScore : Weights → K
  | [] => 0
  | (w,k)::p => k * targetEntry w + targetScore p

private theorem target_score (p : Weights) :
    targetScore p = value p (SignedLog.aug ρ FreeBridge.target) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    obtain ⟨w,k⟩ := a
    rw [targetScore,target_entry,ih,value]

def targetTest (p : Weights) : Bool := decide (targetScore p ≠ 0)

theorem targetOK (p : Positive.Weights) (h : targetTest p = true) :
    Positive.value p (SignedLog.aug Positive.ρ FreeBridge.target) ≠ 0 := by
  rw [← target_score]
  exact of_decide_eq_true h

end Burnside.FiniteTest

#print axioms Burnside.FiniteTest.targetOK
