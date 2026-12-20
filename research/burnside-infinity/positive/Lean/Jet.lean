-- codex-2f29
import Frontier
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace Frontier.Jet
abbrev K := ZMod 5
abbrev E := Fin 20 → K
abbrev M := Module.End K E
@[noinline] def cache (v : E) : E :=
  let t := Vector.ofFn v
  fun i => t[i.val]'(by exact i.isLt)
theorem cache_eq (v : E) : cache v = v := by
  funext i
  simp [cache]

def rawA (v : E) (i : Fin 20) : K :=
  match i.val with
  | 0 => v 0
  | 1 => v 1 + v 0
  | 2 => v 2 + v 1
  | 3 => v 3 + 2 * v 4 + 4 * v 5 + 4 * v 10 + v 12 + 3 * v 14 + v 16
  | 4 => v 4 + 2 * v 2
  | 5 => v 5
  | 6 => v 6 + 3 * v 4 + 3 * v 8 + 4 * v 9 + 2 * v 12 + 2 * v 13 + v 15 + 4 * v 16 + v 17
  | 7 => v 7 + 3 * v 4
  | 8 => v 8 + 2 * v 5
  | 9 => v 9 + v 5
  | 10 => v 10
  | 11 => v 11
  | 12 => v 12 + 2 * v 8 + v 9
  | 13 => v 13 + 2 * v 8 + 3 * v 9 + v 10 + 4 * v 14
  | 14 => v 14 + v 10
  | 15 => v 15 + v 9 + 4 * v 10 + 2 * v 14
  | 16 => v 16 + 4 * v 10 + 2 * v 12
  | 17 => v 17 + 3 * v 10 + v 12 + 2 * v 13 + 4 * v 14 + v 15
  | 18 => v 18 + 3 * v 12 + 4 * v 13 + 3 * v 14 + 2 * v 15
  | _ => v 19 + 2 * v 12

set_option maxHeartbeats 1500000 in
def linA : M where
  toFun v := cache (rawA v)
  map_add' v w := by
    rw [cache_eq,cache_eq,cache_eq]
    funext i
    fin_cases i <;> simp [rawA] <;> ring
  map_smul' k v := by
    rw [cache_eq,cache_eq]
    funext i
    fin_cases i <;> simp [rawA] <;> ring

def rawB (v : E) (i : Fin 20) : K :=
  match i.val with
  | 0 => v 0
  | 1 => v 1
  | 2 => v 2
  | 3 => v 3 + 4 * v 1 + 4 * v 2 + 3 * v 4 + 3 * v 9 + v 13
  | 4 => v 4
  | 5 => v 5 + v 2
  | 6 => v 6 + v 3
  | 7 => v 7
  | 8 => v 8 + v 4
  | 9 => v 9
  | 10 => v 10 + v 5
  | 11 => v 11 + v 6
  | 12 => v 12 + v 7
  | 13 => v 13
  | 14 => v 14 + v 8
  | 15 => v 15 + 2 * v 9 + v 12
  | 16 => v 16 + 2 * v 9 + v 10 + v 14
  | 17 => v 17 + v 10 + 2 * v 12 + v 14 + v 19
  | 18 => v 18 + 3 * v 10 + v 11 + 2 * v 12 + 2 * v 19
  | _ => v 19

set_option maxHeartbeats 1500000 in
def linB : M where
  toFun v := cache (rawB v)
  map_add' v w := by
    rw [cache_eq,cache_eq,cache_eq]
    funext i
    fin_cases i <;> simp [rawB] <;> ring
  map_smul' k v := by
    rw [cache_eq,cache_eq]
    funext i
    fin_cases i <;> simp [rawB] <;> ring

end Frontier.Jet
