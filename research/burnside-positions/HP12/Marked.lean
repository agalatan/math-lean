-- codex-2f29
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Petresco
import Pairing

namespace Burnside5.Burnside.Marked

abbrev Mat := Matrix (Fin 14) (Fin 14) (ZMod 5)
abbrev Raw := ℕ → ℕ → ℕ

def evalM (u : Raw) : Mat := fun i j ↦ u i j

def dot (u v : Raw) (i j k : ℕ) : ℕ :=
  if u i k = 0 then 0 else u i k * v k j

def sumUp (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumUp f n + f n

def mulM (u v : Raw) : Raw := fun i j ↦ sumUp (dot u v i j) 14 % 5
def oneM : Raw := fun i j ↦ if i = j then 1 else 0
def powM (u : Raw) : ℕ → Raw
  | 0 => oneM
  | n+1 => mulM (powM u n) u

def test (u v : Raw) : Bool :=
  (List.range 14).all fun i ↦
    (List.range 14).all fun j ↦ u i j == v i j

theorem sumUp_eq (f : ℕ → ℕ) (n : ℕ) :
    sumUp f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sumUp]
  | succ n ih => rw [sumUp, ih, Finset.sum_range_succ]

theorem test_sound {u v : Raw} (h : test u v = true) : evalM u = evalM v := by
  refine Matrix.ext (fun i j ↦ ?_)
  simp only [test,List.all_eq_true,List.mem_range,beq_iff_eq] at h
  simp only [evalM, h _ i.isLt _ j.isLt]

theorem eval_one : evalM oneM = 1 := by
  refine Matrix.ext (fun i j ↦ ?_)
  rw [Matrix.one_apply]
  simp [evalM,oneM,Fin.ext_iff]

theorem eval_mul (u v : Raw) : evalM (mulM u v) = evalM u * evalM v := by
  refine Matrix.ext (fun i j ↦ ?_)
  rw [Matrix.mul_apply]
  change ((sumUp _ _ % 5 : ℕ) : ZMod 5) = _
  rw [ZMod.natCast_mod, sumUp_eq, ← Fin.sum_univ_eq_sum_range, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  by_cases h : u i k = 0 <;> simp [evalM,dot,h]

theorem eval_pow (u : Raw) (n : ℕ) : evalM (powM u n) = evalM u ^ n := by
  induction n with
  | zero => rw [powM, eval_one, pow_zero]
  | succ n ih => rw [powM, eval_mul, ih, pow_succ]

def shift (a : ℕ) : Raw := fun i j ↦
  if i = j then 1 else if i+1 = j ∧ i % 5 = a then 1 else 0

def A := shift 3
def C := shift 4
def B : Raw := fun i j ↦
  if i = j then 1 else if i+1 = j ∧ i % 5 < 3 then 1 else 0

def X := mulM A (powM B 4)
def Y := mulM B (powM C 4)

abbrev RP := Raw × Raw

def pairR (u : Raw) : RP := (u,powM u 4)
def prodR (u v : RP) : RP := (mulM u.1 v.1,mulM v.2 u.2)
def powR (u : RP) (n : ℕ) : RP := (powM u.1 n, powM u.2 n)
def commR (u v : RP) : RP := prodR (prodR v u).swap (prodR u v)

def Xr := pairR X
def Yr := pairR Y

def c2 (u v : RP) : RP := prodR (powR (prodR u v) 2).swap (prodR (powR u 2) (powR v 2))
def c3 (u v : RP) : RP :=
  prodR (prodR (powR (prodR u v) 3) (powR (c2 u v) 3)).swap (prodR (powR u 3) (powR v 3))
def c4 (u v : RP) : RP :=
  prodR (prodR (prodR (powR (prodR u v) 4) (powR (c2 u v) 6))
    (powR (c3 u v) 4)).swap (prodR (powR u 4) (powR v 4))

def zR (u v : RP) : RP :=
  [u,v,v,u,v,u,v,v,u,u,u].foldl commR v

def passed (u v : RP) : Bool :=
  [u,v,prodR u v,c2 u v,c3 u v,c4 u v].all fun w ↦ test (powM w.1 5) oneM

def extra (k : ℕ) : Raw := fun i j ↦
  if i = 0 ∧ j = 13 then k else oneM i j

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem testX : passed Xr Yr = true := by decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem testY : passed Yr Xr = true := by decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem testZ : test (commR (zR Xr Yr) Xr).1 (extra 2) = true ∧
    test (commR (zR Xr Yr) Yr).1 (extra 3) = true ∧
    test (powM (prodR Xr (powR Yr 2)).1 5) oneM = false := by decide +kernel
end Burnside5.Burnside.Marked
