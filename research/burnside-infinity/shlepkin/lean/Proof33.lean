import Moves
namespace Burnside5.Burnside.Shlepkin.PairLaw
open Letter
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem mark33 : holds Free.x Free.y "01100110100110011001011001101001" "10011001011001101001011010010110" ↔
    Law [a,b,a,b,a,a,b,a,b,A,B,A,B,B,A,b,a,a,b,b,a,a,b,b,a,b,a,a,b,a,b,b] := by
  refine (paired [a,b,a,b,b,a,b,a,b,a,a,b,a,b,b,a,B,A,A,B,B,A,A,B,B,A,B,A,A,B,A,B] _ _ (by decide +kernel)).trans ?_
  refine (ce [a,b,a,b,b,a,b,a,b,a,a,b,a,b,b,a,B,A,A,B,B,A,A,B,B,A,B,A,A,B,A,B] [a,b,a,b,b,a,b,a,b,a,a,b,a,b,b,a,B,A,A,B,B,A,A,B,B,A,B,A,A,B,A,B] 0 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,a,a,b,a,b,A,B,A,B,B,A,B,A,A,B,B,A,A,B,B,A,b,a,a,b,a,b,b] [a,b,a,b,b,a,b,a,b,a,a,b,a,b,b,a,B,A,A,B,B,A,A,B,B,A,B,A,A,B,A,B] 4 true true 23 (by decide) (by decide +kernel)).trans ?_
  refine (fe [a,b,a,b,a,a,b,a,b,A,B,A,B,B,A,B,A,A,B,B,A,A,B,B,A,b,a,a,b,a,b,b] [b,a,a,b,b,a,a,b,b,a,b,a,a,b,a,b,b,a,b,a,b,a,a,b,a,b,A,B,A,B,B,A] 16 [b,b,a,a] 1 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,a,a,b,a,b,A,B,A,B,B,A,b,a,a,b,b,a,a,b,b,a,b,a,a,b,a,b,b] [b,a,a,b,b,a,a,b,b,a,b,a,a,b,a,b,b,a,b,a,b,a,a,b,a,b,A,B,A,B,B,A] 1 false false 15 (by decide) (by decide +kernel)).trans ?_
  exact Iff.rfl

theorem mark266 : holds Free.x Free.y "0101101001010110011001010110100101" "1010010110101001100110101001011010" ↔
    Law [a,b,a,B,B,a,a,b,b,A,A,B,B,a,a,B,A,B,a,a,B,B,A,A,b,b,a,a,B,B] := by
  refine (paired [a,a,b,b,a,a,a,b,a,b,a,a,a,b,b,a,a,B,B,A,A,B,B,B,A,B,A,B,B,B,A,A,B,B] _ _ (by decide +kernel)).trans ?_
  refine (ce [a,a,b,b,a,a,a,b,a,b,a,a,a,b,b,a,a,B,B,A,A,B,B,B,A,B,A,B,B,B,A,A,B,B] [a,a,b,b,A,A,b,a,b,A,A,b,b,a,a,B,B,A,A,b,b,A,B,A,b,b,A,A,B,B] 0 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,B,B,a,a,b,b,A,A,B,B,a,a,B,A,B,a,a,B,B,A,A,b,b,a,a,B,B] [a,a,b,b,A,A,b,a,b,A,A,b,b,a,a,B,B,A,A,b,b,A,B,A,b,b,A,A,B,B] 1 false true 6 (by decide) (by decide +kernel)).trans ?_
  exact Iff.rfl

theorem implies33 (h : Law [a,b,a,b,a,a,b,a,b,A,B,A,B,B,A,b,a,a,b,b,a,a,b,b,a,b,a,a,b,a,b,b]) :
    Law [a,b,a,B,B,a,a,b,b,A,A,B,B,a,a,B,A,B,a,a,B,B,A,A,b,b,a,a,B,B] := by
  have node33_1 : Law [a,b,a,b,a,b,a,a,b,A,B,B,A,A,B,B,A,A,B,A,B,A,B,A,B,B,A,b,a,a,b,b,a,a,b,b] := by
    have i := (oe [a,b,a,b,a,a,b,a,b,A,B,A,B,B,A,b,a,a,b,b,a,a,b,b,a,b,a,a,b,a,b,b] [a,B,A,B,A,A,B,a,b,b,a,a,b,b,a,a,b,a,b,b,a,b,a,a,b,a,b,a,b,b,a,b] 1 true false 8 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,b,a,a,b,a,b,A,B,A,B,B,A,b,a,a,b,b,a,a,b,b,a,b,a,a,b,a,b,b] [B,A,B,B,A,B,A,B,A,A,B,A,B,a,b,a,b,b,a,B,A,A,B,B,A,A,B,B,A,B,A,A] 4 false false 28 (by decide) (by decide +kernel))
    have e := (ce ([a,B,A,B,A,A,B,a,b,b,a,a,b,b,a,a,b,a,b,b,a,b,a,a,b,a,b,a,b,b,a,b] ++ [B,A,B,B,A,B,A,B,A,A,B,A,B,a,b,a,b,b,a,B,A,A,B,B,A,A,B,B,A,B,A,A]) [B,A,B,A,A,B,a,b,b,a,a,b,b,a,a,b,a,b,a,b,a,b,b,a,B,A,A,B,B,A,A,B,B,A,B,A] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,a,b,a,a,b,A,B,B,A,A,B,B,A,A,B,A,B,A,B,A,B,B,A,b,a,a,b,b,a,a,b,b] [B,A,B,A,A,B,a,b,b,a,a,b,b,a,a,b,a,b,a,b,a,b,b,a,B,A,A,B,B,A,A,B,B,A,B,A] 1 true false 21 (by decide) (by decide +kernel))
    exact e.mp (both (i.mpr h) (j.mpr h))
  have node33_2 : Law [a,b,a,b,a,b,a,a,b,A,B,B,A,A,B,B,A,b,a,B,A,b,a,a,b,b,a,a,b,b] := by
    have e := (fe [a,b,a,b,a,b,a,a,b,A,B,B,A,A,B,B,A,A,B,A,B,A,B,A,B,B,A,b,a,a,b,b,a,a,b,b] [A,B,a,b,A,B,B,A,A,B,B,A,A,B,A,B,A,B,A,B,B,A,b,a,a,b,b,a,a,b] 0 [B,A] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,a,b,a,a,b,A,B,B,A,A,B,B,A,b,a,B,A,b,a,a,b,b,a,a,b,b] [A,B,a,b,A,B,B,A,A,B,B,A,A,B,A,B,A,B,A,B,B,A,b,a,a,b,b,a,a,b] 4 true false 17 (by decide) (by decide +kernel))
    exact e.mp node33_1
  have node33_3 : Law [a,b,a,B,B,a,a,b,b,A,A,B,B,a,a,B,A,B,a,a,B,B,A,A,b,b,a,a,B,B] := by
    have e := (fe [a,b,a,b,a,b,a,a,b,A,B,B,A,A,B,B,A,b,a,B,A,b,a,a,b,b,a,a,b,b] [A,B,a,b,A,B,B,A,A,B,B,A,b,a,B,A,b,a,a,b,b,a,a,b] 0 [B,A] 1 (by decide +kernel)).symm.trans (oe [a,b,a,B,B,a,a,b,b,A,A,B,B,a,a,B,A,B,a,a,B,B,A,A,b,b,a,a,B,B] [A,B,a,b,A,B,B,A,A,B,B,A,b,a,B,A,b,a,a,b,b,a,a,b] 2 false false 7 (by decide) (by decide +kernel))
    exact e.mp node33_2
  exact node33_3

#print axioms implies33

theorem suffices33 (h : holds Free.x Free.y "01100110100110011001011001101001" "10011001011001101001011010010110") : Finite Free.B :=
  free_row266.mpr (mark266.mpr (implies33 (mark33.mp h)))
#print axioms suffices33
end Burnside5.Burnside.Shlepkin.PairLaw
