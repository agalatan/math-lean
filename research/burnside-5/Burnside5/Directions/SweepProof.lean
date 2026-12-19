-- Burnside5/Directions/SweepProof.lean
import Burnside5.Directions.Sweep

namespace Burnside5

namespace Burnside.Sweep
open Burnside.Lanes

def dot (f : W → K) : Weights → K
  | [] => 0
  | (w,k)::ws => k * f w + dot f ws

theorem dot_append (f : W → K) (l r : Weights) :
    dot f (l ++ r) = dot f l + dot f r := by
  induction l with
  | nil => exact (by decide : ∀ a : K, a = 0+a) _
  | cons p l ih =>
    obtain ⟨w,k⟩ := p
    rw [List.cons_append,dot,dot,ih]
    exact (by decide : ∀ a b c : K, a+(b+c) = a+b+c) _ _ _

def logCoeff (C : W → W → K) (u w : W) : K :=
  2 * (C w u + C w (u ++ u)) + C w []

variable {C : W → W → K} {i : Nat} {ps : Tape} {w u : W} {r : Row}

theorem Good.combine_ok (h : Good C i w r (u ++ u)) :
    get (combine u.length r) i = logCoeff C u w := by
  have hh : Good C i w r ((u++u)++[]) := by simpa using h
  have last := hh.drop.first
  rw [List.length_append] at last
  rw [combine,get_add,get_mul,get_add,h.first,h.drop.first,last]
  rfl

theorem score_ok (law : Law C) (m : Masks.Match i ps (u ++ u)) (T : Tree)
    (v : valid T w.length = true) (h : w.length ≤ 12 → Good C i w r (u ++ u)) :
    get (score ps u.length T r) i = dot (logCoeff C u) (entries T w) := by
  induction T generalizing w r with
  | tip => exact get_zero i
  | node k l t a b =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at v
    have H := h v.1.1
    have left := a (w := false::w) (r := step false ps r) v.1.2
      (fun hw => H.step_ok law false hw m)
    have right := b (w := true::w) (r := step true ps r) v.2
      (fun hw => H.step_ok law true hw m)
    simp only [score,entries,dot,dot_append,get_add,get_mul,left,right,H.combine_ok]

theorem zerosAt_ok {on : Nat} (o : on.testBit i = true) (v : V)
    (h : get v i = 0) : (zerosAt on v).testBit i = true := by
  simp only [zerosAt,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_and,o]
  unfold Lanes.get at h
  exact (by decide +kernel : ∀ a b c : Bool, decode a b c = 0 →
    ((true ^^ (a || b || c)) || (a && (true ^^ b) && c)) = true) _ _ _ h

theorem plane_ok (law : Law C) {on : Nat} (o : on.testBit i = true)
    (a : Masks.Match i ps u) (q : K × K)
    (e : q.1 * C [false] u + q.2 * C [true] u = 0) :
    (plane on (card false on ps) (card true on ps) q).testBit i = true := by
  apply zerosAt_ok o
  have init := init_good law o a
  rw [get_add,get_mul,get_mul,card,card,
    (init.step_ok law false (by decide) a).first,(init.step_ok law true (by decide) a).first]
  exact e

def powerWord (w : W) := (List.replicate 5 w).flatten

theorem sound (law : Law C) (T : Tree) (P : Planes) (ok : check T P = true)
    (w : W) (hw : w.length ≤ 16)
    (allowed : ∃ q ∈ P, q.1 * C [false] w + q.2 * C [true] w = 0) :
    dot (logCoeff C (powerWord w)) (entries T []) = 0 := by
  unfold check at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨v,all⟩ := ok
  have t := List.all_eq_true.mp all w.length (List.mem_range.mpr (by omega))
  obtain ⟨q,hq,e⟩ := allowed
  obtain ⟨i,o,m⟩ := Masks.covers w
  have a := Masks.copies 5 m
  have b := Masks.concat a a
  have h := init_good law o b
  have A := score_ok (w := []) law b T v (fun _ => h)
  have eq := sizeEq a
  rw [← eq] at A
  unfold powerWord
  rw [← A]
  unfold test at t
  exact allZero_spec _ _ _ (plane_ok law o m q e) (List.all_eq_true.mp t q hq)
end Burnside.Sweep

end Burnside5
