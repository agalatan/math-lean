import Audit7.Words
/-! Kernel replay of the 17-row proof from codex-2127,
research/burnside-star/code/circuits/Reverse.mjs, final table. -/
namespace Wheel125.Polygon
open BurnsideFrontier

variable {G : Type*} [Group G]

def rels : List (W × W) := [
  (mark 1 ++ mark 0 ++ mark 4 ++ mark 3 ++ mark 2,
   [(false,4),(true,4),(false,1),(false,1)]),
  (mark 1 ++ mark 0 ++ mark 4 ++ mark 3 ++ mark 2,
   [(false,4),(false,4),(true,1),(false,4),(true,4),(true,4),(false,4),(true,4),(true,4),(false,1),(true,1),(true,1),(false,4),(true,4),(true,4),(false,4),(true,4),(true,4),(false,4),(true,1),(true,1),(false,1),(true,1),(true,1),(false,1),(true,4),(false,1),(false,1)]),
  (mark 1 ++ mark 0 ++ mark 4 ++ mark 3 ++ mark 2,
   [(false,4),(false,4),(true,1),(false,4),(true,4),(true,4),(false,4),(true,4),(true,4),(false,1),(true,4),(false,1),(true,1),(true,1),(false,1),(true,4),(false,1),(false,1)]),
  (mark 1 ++ mark 0 ++ mark 4 ++ mark 3 ++ mark 2,
   [(false,4),(false,4),(true,1),(false,4),(true,4),(true,4),(false,1)]),
  (mark 1 ++ mark 0 ++ mark 4 ++ mark 3 ++ mark 2,
   [(false,4),(true,1),(true,1),(false,1),(true,4),(false,1),(true,1),(true,1),(false,1),(true,4),(false,1),(true,4),(true,4),(false,4),(true,4),(true,4),(false,4),(true,1),(false,4),(true,4),(true,4),(false,1)]),
  (mark 1 ++ mark 0 ++ mark 4 ++ mark 3 ++ mark 2,
   [(false,4),(true,1),(true,1),(false,1),(true,4),(false,1),(true,1),(true,1),(false,1),(true,1),(true,1),(false,4),(true,1),(false,4),(true,1),(false,4),(true,4),(true,4),(false,1)]),
  (mark 1 ++ mark 0 ++ mark 4 ++ mark 3,
   [(false,4),(true,4),(true,4),(false,1),(true,4),(true,4),(false,1),(true,1),(true,1),(false,1)]),
  (mark 1 ++ mark 0 ++ mark 4 ++ mark 3,
   [(false,4),(true,4),(true,4),(false,4),(true,4),(false,1)]),
  (mark 1 ++ mark 0 ++ mark 4,
   [(false,4),(true,1),(true,1),(false,1),(false,1)]),
  (mark 1 ++ mark 0 ++ mark 4,
   [(false,4),(false,4),(true,4),(true,4)]),
  (mark 1 ++ mark 0 ++ mark 4,
   [(true,1),(true,1),(false,1),(false,1),(true,1),(true,1),(false,4),(true,4),(true,4),(false,4),(true,4),(true,4)]),
  (mark 1 ++ mark 0 ++ mark 4,
   [(true,1),(true,1),(false,1),(true,1),(true,1),(false,1),(true,4),(true,4),(false,4),(true,1),(true,1),(false,1),(true,4),(true,4),(false,1),(true,4),(true,4),(false,1),(true,1),(true,1),(false,4),(true,4),(true,4),(false,4),(true,4),(true,4)]),
  (mark 1 ++ mark 0 ++ mark 4,
   [(true,1),(true,1),(false,1),(true,1),(true,1),(false,1),(true,4),(true,4),(false,4),(true,4),(false,4),(true,4),(true,4),(false,4),(true,4),(true,4)]),
  (mark 1 ++ mark 0,
   [(false,4),(true,1),(false,1),(true,1),(false,1),(true,1),(true,1),(false,1)]),
  (mark 1,
   [(false,1),(true,1),(false,4),(true,4),(true,4),(false,4)]),
  (mark 1,
   [(false,1),(true,1),(true,1),(false,1),(true,4),(true,4),(false,4),(true,4),(false,4),(true,4),(true,4),(false,1),(true,1),(true,1),(false,4),(true,4),(true,4),(false,4)]),
  (mark 1,
   [(false,1),(true,1),(true,1),(false,1),(true,4),(true,4),(false,4),(true,1),(true,1),(false,1),(true,4),(true,4),(false,4),(true,1),(true,1),(false,4),(false,4),(true,1),(true,1),(false,1)])]

def fw : W := mark 0 ++ mark 1 ++ mark 2 ++ mark 3 ++ mark 4
def rv : W := mark 1 ++ mark 0 ++ mark 4 ++ mark 3 ++ mark 2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem forward (h : IsExponentFive G) (x y : G) :
    V x y 0 * V x y 1 * V x y 2 * V x y 3 * V x y 4 = 1 := by
  have q := sound h x y (u := fw) (v := rep (L ++ op Y ++ op Y) 5) (by decide +kernel)
  rw [repeatWord, h] at q
  simpa only [fw,V,app] using q

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
theorem revcheck : nf rv = nf (proofWord rels) := by decide +kernel

theorem backward (h : IsExponentFive G) (x y : G) :
    V x y 4 * V x y 3 * V x y 2 * V x y 1 * V x y 0 = 1 := by
  have q := sound h x y revcheck
  rw [val_proof h,rv,app,app,app,app] at q
  let t := V x y 1 * V x y 0
  have r : t * (V x y 4 * V x y 3 * V x y 2) = 1 := by
    simpa only [t,V,mul_assoc] using q
  have s := mul_eq_one_comm.mp r
  simpa only [t,mul_assoc] using s

#print axioms forward
#print axioms backward
end Wheel125.Polygon
