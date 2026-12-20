-- codex-2f29
import Tables
import Frontier
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Ring

namespace Six
open Frontier
abbrev E := J → K
abbrev M := Module.End K E
abbrev Code := Fin 6 → K
abbrev Vec := Vector K 103

def dot (v : E) : Row → K
  | [] => 0
  | (j,x)::l => x*v j + dot v l

theorem dot_add (v w : E) (l : Row) : dot (v+w) l = dot v l + dot w l := by
  induction l with
  | nil => simp [dot]
  | cons p l ih =>
    obtain ⟨i,x⟩ := p
    simp only [dot,ih,Pi.add_apply]
    ring

theorem dot_smul (t : K) (v : E) (l : Row) : dot (t • v) l = t * dot v l := by
  induction l with
  | nil => simp [dot]
  | cons p l ih =>
    obtain ⟨i,x⟩ := p
    simp only [dot,ih,Pi.smul_apply,smul_eq_mul]
    ring

def step (i : Bool) : M where
  toFun v j := v j + dot v ((if i then tableB else tableA)[j.val]?.getD [])
  map_add' v w := by funext j; simp only [dot_add,Pi.add_apply]; ring
  map_smul' t v := by
    funext j
    simp only [dot_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

def act (w : W) : M := (w.toList.map step).reverse.prod

theorem act_one : act 1 = 1 := rfl
theorem act_mul (x y : W) : act (x*y) = act y * act x := by simp [act]
theorem act_pow (x : W) (n : ℕ) : act (x^n) = (act x)^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,act_one]
  | succ n ih => rw [pow_succ,act_mul,ih,← pow_succ']

def get (t : Vec) : E := fun i => t[i.val]'(by exact i.isLt)
theorem get_ofFn (v : E) : get (Vector.ofFn v) = v := by funext i; simp [get]

def go (t : Vec) (l : List Bool) : Vec :=
  l.foldl (fun u i => Vector.ofFn (step i (get u))) t

set_option maxHeartbeats 900000 in
theorem read (w : W) (t : Vec) : get (go t w.toList) = act w (get t) := by
  obtain ⟨l⟩ := w
  induction l generalizing t with
  | nil => exact (LinearMap.id_apply _).symm
  | cons i l ih =>
    simp only at ih ⊢
    rw [go,List.foldl_cons,← go]
    rw [ih,get_ofFn,FreeMonoid.ofList_cons,act_mul,mul_apply_eq_comp]
    have hi : act (FreeMonoid.of i) = step i := by
      change step i * (1:M) = step i
      exact mul_one _
    rw [hi]

def diff (c : Code) (v : E) (j : J) : K :=
  if j = 51 then c 0 * v 10 else
  if j = 88 then c 0 * v 4 else
  if j = 84 then
    c 0*(v 0+2*v 10+v 21+4*v 22) + c 1*(v 1+2*v 18) + c 2*(v 2+2*v 10) +
    c 3*v 3 + c 4*v 4 + c 5*v 5
  else 0

def D (c : Code) : M where
  toFun := diff c
  map_add' x y := by
    funext j
    simp only [diff,Pi.add_apply]
    split_ifs <;> ring
  map_smul' k x := by
    funext j
    simp only [diff,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split_ifs <;> ring

def mark (c : Code) : M := 1 + D c
end Six
