-- codex-2f29. Decode a 361-uniform binary substitution using just five prefix relators.
import Morse

namespace Burnside5.Burnside.Morse
open Subgroup

abbrev W := List Bool

def X : W := [false,false,true,false,true]
def Y : W := [false,false,true,true,false,true,true]
def P : W := (X++Y) ++ (X++Y) ++ X
def Q : W := (Y++X) ++ (Y++X) ++ Y
def U := ((P++P++P).drop 3).take 83
def V := ((Q++Q).drop 3).take 58
def spacer : W := [false,true,true,false]
def R := U ++ spacer
def T := V ++ spacer
def loop := R ++ T ++ T ++ R ++ T
def first := loop ++ [true]
def turn (i : ℕ) (w : W) := w.drop i ++ w.take i
def offset (c tag : Bool) : ℕ :=
  if c then (if tag then 41 else 12) else (if tag then 207 else 150)
def tile (c tag : Bool) := turn (offset c tag) loop ++ [c]

variable {G : Type*} [Group G] {a b : G}

private theorem rotate (a b : G) (i : ℕ) (w : W) :
    ev a b (turn i w) = (ev a b (w.take i))⁻¹ * ev a b w * ev a b (w.take i) := by
  have e : ev a b w = ev a b (w.take i) * ev a b (w.drop i) := by
    rw [← cat,List.take_append_drop]
  rw [turn,cat,e,inv_mul_cancel_left]

private theorem unturn (i : ℕ) (w : W) (h : ev a b (turn i w) ^ 5 = 1) :
    ev a b w ^ 5 = 1 := by
  have conj (x y : G) : (x⁻¹*y*x)^5 = x⁻¹*y^5*x := by simp only [pow_succ,pow_zero,one_mul,mul_assoc,mul_inv_cancel_left]
  rw [rotate,conj] at h
  have e := congrArg (fun z => ev a b (w.take i) * z * (ev a b (w.take i))⁻¹) h
  simpa only [← mul_assoc,mul_inv_cancel,one_mul,mul_one,mul_inv_cancel_right] using e

def StartLaw (a b : G) := ∀ n ∈ ([1,12,29,87,361] : List ℕ), ev a b (first.take n) ^ 5 = 1

private theorem collision (a b : G) (hxy : ev a b (X++Y)^5 = 1) (hp : ev a b P^5 = 1) :
    ev a b U = ev a b V := by
  have e : ev a b P * ev a b Q = 1 := by
    rw [← cat, show P++Q = (X++Y) ++ (X++Y) ++ (X++Y) ++ (X++Y) ++ (X++Y) by rfl]
    simpa only [cat,pow_succ,pow_zero,one_mul] using hxy
  have f : ev a b P ^ 3 = ev a b Q ^ 2 := by
    apply mul_right_cancel (b := ev a b P ^ 2)
    rw [← pow_add,show (3:ℕ)+2 = 5 from rfl,hp,eq_inv_of_mul_eq_one_right e,inv_pow,inv_mul_cancel]
  have z : ev a b (P++P++P) = ev a b (Q++Q) := by
    simpa only [cat,pow_succ,pow_zero,one_mul] using f
  rw [show P++P++P = [false,false,true] ++ U ++ [true] by rfl,
      show Q++Q = [false,false,true] ++ V ++ [true] by rfl, cat,cat,cat,cat] at z
  exact mul_left_cancel (mul_right_cancel z)

set_option maxRecDepth 8192 in
theorem bootstrap (h : StartLaw a b) : a^5 = 1 ∧ b^5 = 1 ∧ ev a b loop = 1 := by
  have ha := h 1 (by decide)
  rw [show first.take 1 = [false] from rfl,show ev a b [false] = a by simp [ev]] at ha
  have hx : ev a b (turn 3 (X++Y))^5 = 1 := h 12 (by decide)
  have hp : ev a b (turn 3 P)^5 = 1 := h 29 (by decide)
  have hr : ev a b R ^ 5 = 1 := h 87 (by decide)
  have hw : ev a b first ^ 5 = 1 := h 361 (by decide)
  have uv := collision a b (unturn _ _ hx) (unturn _ _ hp)
  have rt : ev a b T = ev a b R := by rw [T,R,cat,cat,uv]
  have w : ev a b loop = 1 := by
    unfold loop
    simp only [cat,rt]
    simpa only [pow_succ,pow_zero,one_mul] using hr
  rw [first,cat,w,one_mul,show ev a b [true] = b by simp [ev]] at hw
  exact ⟨ha,hw,w⟩

theorem decoded (h : ev a b loop = 1) (c tag : Bool) :
    ev a b (tile c tag) = if c then b else a := by
  rw [tile,cat,rotate,h,mul_one,inv_mul_cancel,one_mul]
  simp [ev]

#print axioms bootstrap
#print axioms decoded
end Burnside5.Burnside.Morse
