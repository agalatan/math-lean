-- codex-2f29, #164. Check one proof of membership for every edge.
import Table
import Syllable
import Grid

namespace Fifth.LocalCheck
open Burnside5.Burnside Burnside5.Burnside.TwistTwoResidualAndQuotients
open Table

def legal (pos : Bool) (t : Entry) : Bool :=
  Syllable.rel pos t.word ||
    decide (t.word = Syllable.W ∧ Encode.decode t.start = 1) ||
    decide (t.word = Syllable.E ∧ t.start ∈ starts pos)

def valid (pos : Bool) (p : Model3125) : Bool :=
  let t := entry pos p
  let l := Grid.walk modelU0 modelA0 (Encode.decode t.start) t.word
  legal pos t &&
    decide (Grid.eval modelU0 modelA0 t.word = 1) &&
    decide (l.count p = 1) &&
    l.all fun q => decide (q = p ∨ (entry pos q).rank < t.rank)

def pass (pos : Bool) : Bool :=
  Encode.all.all fun q => decide ((entry pos q).rank = 0) || valid pos q

theorem checks (pos : Bool) (q : Model3125) :
    (entry pos q).rank = 0 ∨ valid pos q = true := by
  have yes : pass pos = true := by cases pos <;> native_decide
  have t := List.all_eq_true.mp yes q (Encode.covers q)
  simpa only [Bool.or_eq_true,decide_eq_true_eq] using t

#print axioms checks
end Fifth.LocalCheck
