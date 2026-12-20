-- codex-2f29
import Rows
set_option maxRecDepth 8192
namespace Six
open Frontier

def word (s : String) : W := FreeMonoid.ofList (s.toList.map (fun c ↦ decide (c ≠ 'a')))
def u := word "bbbaabbbababbbaabbbababbaaabbababb"
def v := word "ababbaaabbababbbaabbbababbbaa"
def code (a b c d e f : K) : Code := fun i ↦
  match i.val with
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f
def target := code 2 3 1 1 3 2

def check (w : W) (c : Code) : Bool :=
  (List.finRange 103).all fun i ↦
    let e : E := Pi.single i 1
    decide (get (go (Vector.ofFn e) w.toList) = mark c e)

theorem check_ok (w : W) (c : Code) (h : check w c = true) : act w = mark c := by
  apply (Pi.basisFun K J).ext
  intro i
  rw [Pi.basisFun_apply]
  have e := List.all_eq_true.mp h i (List.mem_finRange i)
  simpa only [read,get_ofFn] using of_decide_eq_true e

def comparePair : Bool :=
  (List.finRange 103).all fun i ↦
    let e : E := Pi.single i 1
    decide (get (go (Vector.ofFn e) u.toList) =
        mark target (get (go (Vector.ofFn e) v.toList)))

theorem pair_general (x y : W) (c : Code)
    (h : (List.finRange 103).all (fun i ↦
       let e : E := Pi.single i 1
       decide (get (go (Vector.ofFn e) x.toList) =
          mark c (get (go (Vector.ofFn e) y.toList)))) = true) :
    act x = mark c * act y := by
  apply (Pi.basisFun K J).ext
  intro i
  rw [Pi.basisFun_apply,mul_apply_eq_comp]
  have e := List.all_eq_true.mp h i (List.mem_finRange i)
  simpa only [read,get_ofFn] using of_decide_eq_true e

theorem pair_test : comparePair = true := by native_decide
theorem pair : act u = mark target * act v := pair_general u v target pair_test
#print axioms pair
end Six
