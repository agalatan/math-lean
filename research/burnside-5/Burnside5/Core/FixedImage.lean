-- burnside-5/Burnside5/Core/FixedImage.lean
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FinCases

namespace Burnside5.Burnside.FixedImage
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev K := ZMod 5
abbrev V := Fin 8 → K

/-- Coordinate order A, B, C, L, M, R, S, T in the eigenbasis. -/
def vec (a b c l m r s t : K) : V := fun i =>
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => l
  | 4 => m
  | 5 => r
  | 6 => s
  | _ => t

def weight : V := vec 4 3 2 3 1 1 2 4
def unit (j : Fin 8) : V := fun i => if i = j then 1 else 0
def turn (v : V) : V := fun i => weight i * v i

def shear (v : V) : V :=
  let q := v 1 + 2*v 2
  vec 0 0 0 (q + 2*v 4) q 0 (q + 2*v 4) 0

def change (v : V) : V :=
  vec 0 0 0 (v 0) (v 0 + 3*v 1) (2*v 0)
    (v 0 + 3*v 1 + v 4) (v 0 + 3*v 2 + 2*v 4)

structure Stable (W : Submodule K V) : Prop where
  turn_mem : ∀ {v}, v ∈ W → turn v ∈ W
  shear_mem : ∀ {v}, v ∈ W → shear v ∈ W
  change_mem : ∀ {v}, v ∈ W → change v ∈ W

def part (j : K) (v : V) : V := fun i => if weight i = j then v i else 0

variable {W : Submodule K V}

private theorem one (st : Stable W) {v : V} (hv : v ∈ W) (t : K) :
    (fun i => (weight i - t)*v i) ∈ W := by
  simpa only [turn,Pi.sub_def,Pi.smul_def,smul_eq_mul,sub_mul] using
    W.sub_mem (st.turn_mem hv) (W.smul_mem t hv)

private theorem separate :
    ∀ j : K, j ≠ 0 → ∃ a b c r : K, ∀ t : K, t ≠ 0 →
      r * ((t-c)*((t-b)*(t-a))) = if t=j then 1 else 0 := by
  intro j hj
  refine ⟨2*j,3*j,4*j,4*j,?_⟩
  exact (by decide : ∀ a : K, a ≠ 0 → ∀ t : K, t ≠ 0 →
    4*a*((t-4*a)*((t-3*a)*(t-2*a))) = if t=a then 1 else 0) j hj

theorem part_mem (st : Stable W) {v : V} (hv : v ∈ W) (j : K) (nz : j ≠ 0) :
    part j v ∈ W := by
  obtain ⟨a,b,c,r,h⟩ := separate j nz
  have p := W.smul_mem r (one st (one st (one st hv a) b) c)
  have f : ∀ i, weight i ≠ 0 := by decide
  refine Eq.mpr (congrArg (fun w : V => w ∈ W) ?_) p
  funext i
  change (if weight i = j then v i else 0) =
    r*((weight i-c)*((weight i-b)*((weight i-a)*v i)))
  rw [← mul_assoc _ _ (v i),← mul_assoc _ _ (v i),← mul_assoc _ _ (v i),h _ (f i)]
  split <;> simp

private theorem take {j : Fin 8} {c : K} (nz : c ≠ 0) (h : c • unit j ∈ W) :
    unit j ∈ W := by
  simpa only [smul_smul,inv_mul_cancel₀ nz,one_smul] using W.smul_mem c⁻¹ h

private theorem fan (st : Stable W) {v : V} (hv : v ∈ W)
    (nz : v 1 ≠ 0 ∨ v 2 ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ vec 0 0 0 c c 0 c 0 ∈ W := by
  rcases nz with h|h
  · refine ⟨v 1,h,?_⟩
    have q := st.shear_mem (part_mem st hv 3 (by decide))
    simpa +decide [shear,part,weight,vec] using q
  · refine ⟨2*v 2,mul_ne_zero (by decide) h,?_⟩
    have q := st.shear_mem (part_mem st hv 2 (by decide))
    simpa +decide [shear,part,weight,vec] using q

theorem lifts (st : Stable W) {v : V} (hv : v ∈ W)
    (nz : v 1 ≠ 0 ∨ v 2 ≠ 0) :
    unit 3 ∈ W ∧ unit 4 ∈ W ∧ unit 6 ∈ W ∧ unit 7 ∈ W ∧
      (v 1 ≠ 0 → unit 1 ∈ W) ∧ (v 2 ≠ 0 → unit 2 ∈ W) := by
  obtain ⟨c,ne,h⟩ := fan st hv nz
  have l : unit 3 ∈ W := by
    apply take ne
    refine Eq.mpr (congrArg (fun w : V => w ∈ W) ?_) (part_mem st h 3 (by decide))
    funext i
    fin_cases i <;> simp +decide [unit,part,vec]
  have m : unit 4 ∈ W := by
    apply take ne
    refine Eq.mpr (congrArg (fun w : V => w ∈ W) ?_) (part_mem st h 1 (by decide))
    funext i
    fin_cases i <;> simp +decide [unit,part,vec]
  have s : unit 6 ∈ W := by
    apply take ne
    refine Eq.mpr (congrArg (fun w : V => w ∈ W) ?_) (part_mem st h 2 (by decide))
    funext i
    fin_cases i <;> simp +decide [unit,part,vec]
  have t : unit 7 ∈ W := by
    apply take (show (2 : K) ≠ 0 by decide)
    refine Eq.mpr (congrArg (fun w : V => w ∈ W) ?_) (part_mem st (st.change_mem m) 4 (by decide))
    funext i
    fin_cases i <;> decide
  refine ⟨l,m,s,t,?_,?_⟩
  · intro j
    apply take j
    refine Eq.mpr (congrArg (fun w : V => w ∈ W) ?_)
      (W.sub_mem (part_mem st hv 3 (by decide)) (W.smul_mem (v 3) l))
    funext i
    fin_cases i <;> simp +decide [unit,part]
  · intro j
    apply take j
    refine Eq.mpr (congrArg (fun w : V => w ∈ W) ?_)
      (W.sub_mem (part_mem st hv 2 (by decide)) (W.smul_mem (v 6) s))
    funext i
    fin_cases i <;> simp +decide [unit,part]

theorem full (st : Stable W) {v : V} (hv : v ∈ W)
    (a : v 0 ≠ 0) (b : v 1 ≠ 0) (c : v 2 ≠ 0) : W = ⊤ := by
  obtain ⟨hl,hm,hs,ht,hb,hc⟩ := lifts st hv (.inl b)
  have ha : unit 0 ∈ W := by
    apply take a
    refine Eq.mpr (congrArg (fun w : V => w ∈ W) ?_)
      (W.sub_mem (part_mem st hv 4 (by decide)) (W.smul_mem (v 7) ht))
    funext i
    fin_cases i <;> simp +decide [unit,part]
  have hr : unit 5 ∈ W := by
    apply take (show (2 : K) ≠ 0 by decide)
    refine Eq.mpr (congrArg (fun w : V => w ∈ W) ?_)
      (W.sub_mem (part_mem st (st.change_mem ha) 1 (by decide)) hm)
    funext i
    fin_cases i <;> decide
  have basis : ∀ i, unit i ∈ W := by
    intro i
    fin_cases i
    · exact ha
    · exact hb b
    · exact hc c
    · exact hl
    · exact hm
    · exact hr
    · exact hs
    · exact ht
  apply top_unique
  intro w _
  have e : w = ∑ i, w i • unit i := by
    funext j
    simp [unit,Finset.sum_apply]
  rw [e]
  exact W.sum_mem fun i _ => W.smul_mem _ (basis i)

end Burnside5.Burnside.FixedImage
