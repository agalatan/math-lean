-- Burnside5/Core/Cubic.lean
import Burnside5.Core.SolvableLift
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace Burnside5

namespace Burnside.Cubic
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem interpolate : ∀ f : ZMod 5, ∃ c d p q : ZMod 5,
    c ≠ 0 ∧ d ≠ 0 ∧ c + d = f ∧ c*p+d*q = 1 ∧ c*p^2 + d*q^2 = 0 := by
  decide

def jump (s c : ZMod 5) := (s+c)^3-s^3

theorem insertion (t c b u v : ZMod 5) :
    t + u * jump 0 b + v * jump b c + u * jump (b+c) (-b) =
    t + v * jump b c - 3*b*c*(b+c)*u := by
  unfold jump
  ring

theorem solvable : ∀ c v t : ZMod 5, c ≠ 0 → ∃ b u : ZMod 5, b ≠ 0 ∧
    t + v * jump b c - 3*b*c*(b+c)*u = 0 := by
  decide

def moments : List (Nat × Nat) → Nat → Nat → Nat × Nat
  | [], s, t => (s,t)
  | (c,u)::xs, s, t =>
    moments xs ((s+c)%5) ((t+u*c*(3*s*s+3*s*c+c*c))%5)

def blocks : List (List (Nat × Nat)) :=
  [[(1,1),(1,0),(1,0),(4,1),(4,1),(3,2),(3,2),(2,1),(3,1),(2,3),(3,3),(4,3),(4,3),(3,1),(3,1),(3,4),(2,3),(2,3),(1,1),(1,1),(2,3),(1,1),(4,4),(1,3),(2,2)],
  [(3,0),(4,0),(1,3),(2,4),(2,4),(4,2),(2,2),(4,1),(4,1),(2,4),(3,3),(2,2),(1,3),(1,0),(4,4),(2,4),(1,3),(2,1),(4,1),(4,3),(4,2),(4,2),(4,3),(1,3),(2,1),(3,2)],
  [(3,2),(2,3),(3,1),(1,1),(4,1),(3,3),(3,1),(3,2),(3,2),(1,2),(2,0),(4,2),(2,3),(2,3),(2,3),(1,1),(1,1),(3,2),(3,3),(3,3),(4,4),(3,2),(3,2),(4,4),(4,1),(2,0),(2,2),(1,1),(3,2)],
  [(2,3),(2,1),(2,2),(4,4),(2,3),(4,4),(3,0),(2,3),(2,4),(4,4),(4,0),(4,4),(2,3),(4,2),(1,1),(1,2),(1,3),(2,1),(1,2),(1,3),(2,1),(1,4),(4,4),(1,0),(4,3)],
  [(3,3),(1,2),(4,1),(2,4),(4,4),(2,4),(1,1),(3,3),(3,1),(1,1),(4,4),(1,2),(4,1),(4,1),(1,1),(1,1),(1,0),(1,2),(4,0),(4,1),(1,2)],
  [(3,4),(3,4),(4,4),(1,3),(3,2),(2,3),(4,0),(3,3),(2,1),(2,3),(3,4),(3,2),(2,3),(2,4),(1,1),(3,1),(2,3),(3,2),(1,0),(2,3),(3,4),(1,2),(2,1)],
  [(0,0),(0,0)]]

theorem count : blocks.flatten.length = 151 := by decide
theorem cancellation :
    blocks.map (fun xs => moments xs 0 0) = List.replicate 7 (0,0) := by
  decide

end Burnside.Cubic

end Burnside5
