import Proof33
namespace Burnside5.Burnside.Shlepkin.PairLaw
open Letter
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem mark297 : holds Free.x Free.y "0110100101011010011010010101101001" "1001010110100110011001101001010110" ↔
    Law [a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,a,B,a,a,B,a,B,a,a,B] := by
  refine (paired [a,b,b,a,a,a,b,b,a,b,b,a,a,a,b,b,a,B,A,A,A,B,B,A,B,A,B,A,B,B,A,A,A,B] _ _ (by decide +kernel)).trans ?_
  refine (ce [a,b,b,a,a,a,b,b,a,b,b,a,a,a,b,b,a,B,A,A,A,B,B,A,B,A,B,A,B,B,A,A,A,B] [a,b,b,A,A,b,b,a,b,b,A,A,b,b,a,B,a,a,B,B,A,B,A,B,A,B,B,a,a,B] 0 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,a,b,b,A,A,b,A,B,B,a,a,B,B,A,B,B,a,a,B,B,A,b,A,A,b,b] [a,b,b,A,A,b,b,a,b,b,A,A,b,b,a,B,a,a,B,B,A,B,A,B,A,B,B,a,a,B] 1 false true 5 (by decide) (by decide +kernel)).trans ?_
  refine (fe [a,b,a,b,a,b,b,A,A,b,A,B,B,a,a,B,B,A,B,B,a,a,B,B,A,b,A,A,b,b] [A,B,A,b,A,A,b,A,B,B,a,a,B,B,A,B,B,a,a,B,B,A,b,A,A,b] 0 [B,A] 1 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,B,a,a,B,a,b,b,A,A,b,b,a,b,b,A,A,b,b,a,B,a,a,B] [A,B,A,b,A,A,b,A,B,B,a,a,B,B,A,B,B,a,a,B,B,A,b,A,A,b] 1 false true 23 (by decide) (by decide +kernel)).trans ?_
  refine (fe [a,b,a,B,a,a,B,a,b,b,A,A,b,b,a,b,b,A,A,b,b,a,B,a,a,B] [a,a,B,B,A,B,B,a,a,B,B,A,B,B,a,a,b,b,a,a,B,a,b,a,B,a,a,b,b] 7 [B,B,a,a,B,B,A] 2 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,a,B,a,a,B,a,B,a,a,B] [a,a,B,B,A,B,B,a,a,B,B,A,B,B,a,a,b,b,a,a,B,a,b,a,B,a,a,b,b] 2 false false 15 (by decide) (by decide +kernel)).trans ?_
  exact Iff.rfl

theorem implies297 (h : Law [a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,a,B,a,a,B,a,B,a,a,B]) :
    Law [a,b,a,B,B,a,a,b,b,A,A,B,B,a,a,B,A,B,a,a,B,B,A,A,b,b,a,a,B,B] := by
  have node297_1 : Law [a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,A,b,A,A,b,A,A,b,A,B,a,a,B] := by
    have e := (fe [a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,A,b,A,A,b,A,A,b,A,B,a,a,B] [a,B,a,a,B,a,B,a,a,B,a,b,a,b,b,A,A,B,B,A,A,b,b,a,b] 16 [a,a,B] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,a,B,a,a,B,a,B,a,a,B] [a,B,a,a,B,a,B,a,a,B,a,b,a,b,b,A,A,B,B,A,A,b,b,a,b] 1 false false 15 (by decide) (by decide +kernel))
    exact e.mpr h
  have node297_2 : Law [a,b,a,B,a,a,b,b,A,A,b,b,a,b,b,a,b,b,A,b,b,a,b,b,a,b,b,A,A,b,b,a,a,B] := by
    have e := (fe [a,b,a,B,a,a,b,b,A,A,b,b,a,b,b,a,b,b,A,b,b,a,b,b,a,b,b,A,A,b,b,a,a,B] [B,B,A,B,B,A,A,b,b,a,b,b,a,b,b,A,A,b,b,a,a,B,a,b,a,B,a,a,b,b,a,a] 10 [A,B,B] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,A,b,A,A,b,A,A,b,A,B,a,a,B] [B,B,A,B,B,A,A,b,b,a,b,b,a,b,b,A,A,b,b,a,a,B,a,b,a,B,a,a,b,b,a,a] 3 false true 0 (by decide) (by decide +kernel))
    exact e.mpr node297_1
  have node297_3 : Law [a,b,a,B,a,a,b,b,A,A,b,b,a,b,b,a,b,b,A,b,b,a,b,b,A,A,B,B,a,a,B,B,a,a,B,B,A,B] := by
    have e := (fe [a,b,a,B,a,a,b,b,A,A,b,b,a,b,b,a,b,b,A,b,b,a,b,b,A,A,B,B,a,a,B,B,a,a,B,B,A,B] [b,b,A,A,b,b,a,a,B,a,b,a,B,a,a,b,b,A,A,b,b,a,b,b,a,b,b,A,b,b,a,b,b,a] 26 [A,A,b,b] 2 (by decide +kernel)).symm.trans (oe [a,b,a,B,a,a,b,b,A,A,b,b,a,b,b,a,b,b,A,b,b,a,b,b,a,b,b,A,A,b,b,a,a,B] [b,b,A,A,b,b,a,a,B,a,b,a,B,a,a,b,b,A,A,b,b,a,b,b,a,b,b,A,b,b,a,b,b,a] 1 false false 25 (by decide) (by decide +kernel))
    exact e.mpr node297_2
  have node297_4 : Law [a,b,a,B,a,a,b,b,A,A,b,b,a,a,B,B,A,B,B,a,B,B,A,B,B,a,B,B,A,B,B,A,B,B,a,a,B,B,a,a,B,B,A,B] := by
    have e := (fe [a,b,a,B,a,a,b,b,A,A,b,b,a,a,B,B,A,B,B,a,B,B,A,B,B,a,B,B,A,B,B,A,B,B,a,a,B,B,a,a,B,B,A,B] [b,b,a,b,b,A,b,b,a,b,b,A,A,B,B,a,a,B,B,a,a,B,B,A,B,a,b,a,B,a,a,b,b,A,A,b,b,a] 14 [A,b,b,a,b,b] 1 (by decide +kernel)).symm.trans (oe [a,b,a,B,a,a,b,b,A,A,b,b,a,b,b,a,b,b,A,b,b,a,b,b,A,A,B,B,a,a,B,B,a,a,B,B,A,B] [b,b,a,b,b,A,b,b,a,b,b,A,A,B,B,a,a,B,B,a,a,B,B,A,B,a,b,a,B,a,a,b,b,A,A,b,b,a] 1 false false 13 (by decide) (by decide +kernel))
    exact e.mpr node297_3
  have node297_5 : Law [a,b,a,b,a,b,b,A,A,B,B,a,a,B,B,A,B,B,A,B,B,a,B,B,A,B,B,A,B,B,a,a,B,B,A,A,b,b] := by
    have e := (fe [a,b,a,b,a,b,b,A,A,B,B,a,a,B,B,A,B,B,A,B,B,a,B,B,A,B,B,A,B,B,a,a,B,B,A,A,b,b] [A,B,A,b,A,A,B,B,a,a,B,B,A,B,B,A,B,B,a,B,B,A,B,B,A,B,B,a,a,B,B,A,A,b] 0 [B,A] 1 (by decide +kernel)).symm.trans (oe [a,b,a,B,a,a,b,b,A,A,b,b,a,b,b,a,b,b,A,b,b,a,b,b,a,b,b,A,A,b,b,a,a,B] [A,B,A,b,A,A,B,B,a,a,B,B,A,B,B,A,B,B,a,B,B,A,B,B,A,B,B,a,a,B,B,A,A,b] 1 false true 31 (by decide) (by decide +kernel))
    exact e.mpr node297_2
  have node297_6 : Law [a,b,a,b,a,b,b,a,b,b,a,b,A,B,A,b,A,A,B,B,a,a,B,B,A,A,b,b,a,b,b,A,A,B,B,a,a,B,B,A,A,b,b] := by
    have i := (oe [a,b,a,B,a,a,b,b,A,A,b,b,a,a,B,B,A,B,B,a,B,B,A,B,B,a,B,B,A,B,B,A,B,B,a,a,B,B,a,a,B,B,A,B] [a,a,B,B,A,B,a,b,a,B,a,a,b,b,A,A,b,b,a,a,B,B,A,B,B,a,B,B,A,B,B,a,B,B,A,B,B,A,B,B,a,a,B,B] 1 false false 38 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,b,a,b,b,A,A,B,B,a,a,B,B,A,B,B,A,B,B,a,B,B,A,B,B,A,B,B,a,a,B,B,A,A,b,b] [b,b,A,A,b,b,a,b,b,a,b,b,A,b,b,a,b,b,a,b,b,A,A,b,b,a,a,B,B,A,B,A,B,A,B,B,a,a] 1 false true 4 (by decide) (by decide +kernel))
    have e := (ce ([a,a,B,B,A,B,a,b,a,B,a,a,b,b,A,A,b,b,a,a,B,B,A,B,B,a,B,B,A,B,B,a,B,B,A,B,B,A,B,B,a,a,B,B] ++ [b,b,A,A,b,b,a,b,b,a,b,b,A,b,b,a,b,b,a,b,b,A,A,b,b,a,a,B,B,A,B,A,B,A,B,B,a,a]) [B,B,A,B,a,b,a,B,a,a,b,b,A,A,b,b,a,a,B,B,A,B,B,a,a,b,b,A,A,b,b,a,a,B,B,A,B,A,B,A,B,B,A] 2 (by decide +kernel)).symm.trans (oe [a,b,a,b,a,b,b,a,b,b,a,b,A,B,A,b,A,A,B,B,a,a,B,B,A,A,b,b,a,b,b,A,A,B,B,a,a,B,B,A,A,b,b] [B,B,A,B,a,b,a,B,a,a,b,b,A,A,b,b,a,a,B,B,A,B,B,a,a,b,b,A,A,b,b,a,a,B,B,A,B,A,B,A,B,B,A] 4 false false 8 (by decide) (by decide +kernel))
    exact e.mp (both (i.mpr node297_4) (j.mpr node297_5))
  have node297_7 : Law [a,b,a,b,a,b,b,a,b,A,B,A,B,B,a,a,b,b,A,A,b,b,a,a,B,B,A,B,B,a,a,b,b,A,A,b,b,a,a,B] := by
    have e := (fe [a,b,a,b,a,b,b,a,b,b,a,b,A,B,A,b,A,A,B,B,a,a,B,B,A,A,b,b,a,b,b,A,A,B,B,a,a,B,B,A,A,b,b] [B,A,B,B,A,B,A,B,A,b,A,A,B,B,a,a,B,B,A,A,b,b,a,b,b,A,A,B,B,a,a,B,B,A,A,b,b,a,b,a] 4 [B,B,A] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,a,b,b,a,b,A,B,A,B,B,a,a,b,b,A,A,b,b,a,a,B,B,A,B,B,a,a,b,b,A,A,b,b,a,a,B] [B,A,B,B,A,B,A,B,A,b,A,A,B,B,a,a,B,B,A,A,b,b,a,b,b,A,A,B,B,a,a,B,B,A,A,b,b,a,b,a] 1 false true 31 (by decide) (by decide +kernel))
    exact e.mp node297_6
  have node297_8 : Law [a,b,a,b,b,A,A,B,B,a,a,B,B,A,A,b,b,a,b,b,A,A,B,B,a,a,B,B,A,A,b,b,a,b,a,B,A,B] := by
    have e := (fe [a,b,a,b,a,b,b,a,b,A,B,A,B,B,a,a,b,b,A,A,b,b,a,a,B,B,A,B,B,a,a,b,b,A,A,b,b,a,a,B] [A,B,A,b,a,b,A,B,A,B,B,a,a,b,b,A,A,b,b,a,a,B,B,A,B,B,a,a,b,b,A,A,b,b,a,a,B,B] 0 [B,A] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,A,A,B,B,a,a,B,B,A,A,b,b,a,b,b,A,A,B,B,a,a,B,B,A,A,b,b,a,b,a,B,A,B] [A,B,A,b,a,b,A,B,A,B,B,a,a,b,b,A,A,b,b,a,a,B,B,A,B,B,a,a,b,b,A,A,b,b,a,a,B,B] 1 false true 35 (by decide) (by decide +kernel))
    exact e.mp node297_7
  have node297_9 : Law [a,b,a,B,a,B,B,A,A,b,b,A,A,B,B,a,a,b,a,a,B,B,A,A,b,b,A,A,B,B,a,a,b,a,a,B,B,A,A,b,b,A,A,B,B,a,B] := by
    have e := (fe [a,b,a,b,b,A,A,B,B,a,a,B,B,A,A,b,b,a,b,b,A,A,B,B,a,a,B,B,A,A,b,b,a,b,a,B,A,B] [B,a,a,b,b,A,A,b,b,a,a,B,B,A,B,B,a,a,b,b,A,A,b,b,a,a,B,B,A,B,B,a,a,b,b,A,A,b,b,a,a,B,a,B,A,B,a] 2 [B,B,a,a,b,b,A,A,b,b,a,a,B,B,A] 1 (by decide +kernel)).symm.trans (oe [a,b,a,B,a,B,B,A,A,b,b,A,A,B,B,a,a,b,a,a,B,B,A,A,b,b,A,A,B,B,a,a,b,a,a,B,B,A,A,b,b,A,A,B,B,a,B] [B,a,a,b,b,A,A,b,b,a,a,B,B,A,B,B,a,a,b,b,A,A,b,b,a,a,B,B,A,B,B,a,a,b,b,A,A,b,b,a,a,B,a,B,A,B,a] 1 true true 1 (by decide) (by decide +kernel))
    exact e.mp node297_8
  have node297_10 : Law [a,b,a,b,b,a,b,b,a,b,A,B,B,A,B,a,B,a,a,b,b,A,A,b,b,a,a,B] := by
    have i := (oe [a,b,a,B,a,B,B,A,A,b,b,A,A,B,B,a,a,b,a,a,B,B,A,A,b,b,A,A,B,B,a,a,b,a,a,B,B,A,A,b,b,A,A,B,B,a,B] [a,B,a,B,B,A,A,b,b,A,A,B,B,a,a,b,a,a,B,B,A,A,b,b,A,A,B,B,a,a,b,a,a,B,B,A,A,b,b,A,A,B,B,a,B,a,b] 1 false false 2 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,b,b,a,b,b,a,b,A,B,B,A,B,a,B,a,a,b,b,A,A,b,b,a,a,B] [B,A,b,A,b,b,a,a,B,B,a,a,b,b,A,b,a,b,a,a,b,a,a,b,a,B,A,A] 1 true false 13 (by decide) (by decide +kernel))
    have e := (ce ([a,B,a,B,B,A,A,b,b,A,A,B,B,a,a,b,a,a,B,B,A,A,b,b,A,A,B,B,a,a,b,a,a,B,B,A,A,b,b,A,A,B,B,a,B,a,b] ++ [B,A,b,A,b,b,a,a,B,B,a,a,b,b,A,b,a,b,a,a,b,a,a,b,a,B,A,A]) [B,a,B,B,A,A,b,b,A,A,B,B,a,a,b,a,a,B,B,A,A,b,b,A,A,B,B,a,a,b,a,b,a,b,a,a,b,a,a,b,a,B,A] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,a,b,b,a,b,b,a,b,A,B,A,b,A,A,B,B,a,a,B,B,A,A,b,b,a,b,b,A,A,B,B,a,a,B,B,A,A,b,b] [B,a,B,B,A,A,b,b,A,A,B,B,a,a,b,a,a,B,B,A,A,b,b,A,A,B,B,a,a,b,a,b,a,b,a,a,b,a,a,b,a,B,A] 1 true false 14 (by decide) (by decide +kernel))
    exact j.mp (right (e.mpr node297_6) (i.mpr node297_9))
  have node297_11 : Law [a,b,a,b,b,a,b,b,a,b,A,B,B,A,B,a,B,A,B,B,a,a,B,B,a,a,B,B,A,B] := by
    have e := (fe [a,b,a,b,b,a,b,b,a,b,A,B,B,A,B,a,B,A,B,B,a,a,B,B,a,a,B,B,A,B] [b,b,A,A,b,b,a,a,B,a,b,a,b,b,a,b,b,a,b,A,B,B,A,B,a,B,a,a] 18 [A,A,b,b] 2 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,a,b,b,a,b,A,B,B,A,B,a,B,a,a,b,b,A,A,b,b,a,a,B] [b,b,A,A,b,b,a,a,B,a,b,a,b,b,a,b,b,a,b,A,B,B,A,B,a,B,a,a] 1 false false 19 (by decide) (by decide +kernel))
    exact e.mpr node297_10
  have node297_12 : Law [a,b,a,b,a,B,A,B,a,B,a,a,b,b,A,A,b,b,a,a,B,a,B,A,B] := by
    have i := (oe [a,b,a,b,b,A,A,B,B,a,a,B,B,A,A,b,b,a,b,b,A,A,B,B,a,a,B,B,A,A,b,b,a,b,a,B,A,B] [a,b,a,a,B,B,A,A,b,b,A,A,B,B,a,a,b,a,a,B,B,A,A,b,b,A,A,B,B,a,a,b,a,b,A,B,A,b] 1 true false 1 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,b,a,B,A,B,a,B,a,a,b,b,A,A,b,b,a,a,B,a,B,A,B] [B,a,b,a,B,A,B,A,B,a,b,a,B,a,B,B,A,A,b,b,A,A,B,B,a] 1 true true 16 (by decide) (by decide +kernel))
    have e := (ce ([a,b,a,a,B,B,A,A,b,b,A,A,B,B,a,a,b,a,a,B,B,A,A,b,b,A,A,B,B,a,a,b,a,b,A,B,A,b] ++ [B,a,b,a,B,A,B,A,B,a,b,a,B,a,B,B,A,A,b,b,A,A,B,B,a]) [b,a,a,B,B,A,A,b,b,A,A,B,B,a,a,b,a,a,B,B,A,A,b,b,A,A,B,B,a,B,a,b,a,B,a,B,B,A,A,b,b,A,A,B,B,a,a] 1 (by decide +kernel)).symm.trans (oe [a,b,a,B,a,B,B,A,A,b,b,A,A,B,B,a,a,b,a,a,B,B,A,A,b,b,A,A,B,B,a,a,b,a,a,B,B,A,A,b,b,A,A,B,B,a,B] [b,a,a,B,B,A,A,b,b,A,A,B,B,a,a,b,a,a,B,B,A,A,b,b,A,A,B,B,a,B,a,b,a,B,a,B,B,A,A,b,b,A,A,B,B,a,a] 1 false false 17 (by decide) (by decide +kernel))
    exact j.mp (right (e.mpr node297_9) (i.mpr node297_8))
  have node297_13 : Law [a,b,a,B,a,B,B,A,A,b,b,A,A,B,B,a,B,B,A,b,a,b,A,b,A,A,B,B,a,a,B,B,A,A,b,A,A,B] := by
    have i := (oe [a,b,a,b,a,B,A,B,a,B,a,a,b,b,A,A,b,b,a,a,B,a,B,A,B] [a,b,A,B,A,b,A,b,b,a,a,B,B,a,a,b,b,A,b,A,B,A,b,a,b] 1 true false 3 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,b,a,B,A,B,a,B,a,a,b,b,A,A,b,b,a,a,B,a,B,A,B] [B,A,B,a,b,a,b,a,B,A,B,a,B,a,a,b,b,A,A,b,b,a,a,B,a] 1 false false 22 (by decide) (by decide +kernel))
    have e := (ce ([a,b,A,B,A,b,A,b,b,a,a,B,B,a,a,b,b,A,b,A,B,A,b,a,b] ++ [B,A,B,a,b,a,b,a,B,A,B,a,B,a,a,b,b,A,A,b,b,a,a,B,a]) [b,A,B,A,b,A,b,b,a,a,B,B,a,a,b,b,A,b,b,a,B,A,B,a,B,a,a,b,b,A,A,b,b,a,a,B,a,a] 1 (by decide +kernel)).symm.trans (oe [a,b,a,B,a,B,B,A,A,b,b,A,A,B,B,a,B,B,A,b,a,b,A,b,A,A,B,B,a,a,B,B,A,A,b,A,A,B] [b,A,B,A,b,A,b,b,a,a,B,B,a,a,b,b,A,b,b,a,B,A,B,a,B,a,a,b,b,A,A,b,b,a,a,B,a,a] 4 false false 37 (by decide) (by decide +kernel))
    exact e.mp (both (i.mpr node297_12) (j.mpr node297_12))
  have node297_14 : Law [a,b,a,b,b,a,b,b,a,B,a,a,b,b,a,a,B,B,a,a,b,a,B,a,b,a,a,b,A,A,b,b,A,B,B,A,B] := by
    have i := (oe [a,b,a,B,a,B,B,A,A,b,b,A,A,B,B,a,B,B,A,b,a,b,A,b,A,A,B,B,a,a,B,B,A,A,b,A,A,B] [A,b,a,b,A,b,A,A,B,B,a,a,B,B,A,A,b,A,A,B,a,b,a,B,a,B,B,A,A,b,b,A,A,B,B,a,B,B] 1 false false 18 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,b,b,a,b,b,a,b,A,B,B,A,B,a,B,A,B,B,a,a,B,B,a,a,B,B,A,B] [b,b,A,b,b,a,a,B,B,a,a,b,b,A,b,A,b,A,b,b,a,a,B,B,A,A,B,B,a,B,B,a,B,B,A,A] 3 true false 14 (by decide) (by decide +kernel))
    have e := (ce ([A,b,a,b,A,b,A,A,B,B,a,a,B,B,A,A,b,A,A,B,a,b,a,B,a,B,B,A,A,b,b,A,A,B,B,a,B,B] ++ [b,b,A,b,b,a,a,B,B,a,a,b,b,A,b,A,b,A,b,b,a,a,B,B,A,A,B,B,a,B,B,a,B,B,A,A]) [b,a,b,A,b,A,A,B,B,a,a,B,B,A,A,b,A,A,B,a,b,b,A,b,b,a,a,B,B,A,A,B,B,a,B,B,a,B,B,a,a] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,a,b,b,a,B,a,a,b,b,a,a,B,B,a,a,b,a,B,a,b,a,a,b,A,A,b,b,A,B,B,A,B] [b,a,b,A,b,A,A,B,B,a,a,B,B,A,A,b,A,A,B,a,b,b,A,b,b,a,a,B,B,A,A,B,B,a,B,B,a,B,B,a,a] 3 true false 14 (by decide) (by decide +kernel))
    exact e.mp (both (i.mpr node297_13) (j.mpr node297_11))
  have node297_15 : Law [a,b,a,b,b,a,b,A,b,A,A,B,B,a,a,B,B,A,A,b,A,b,a,b,b] := by
    have i := (oe [a,b,a,b,a,b,b,a,b,A,B,A,B,B,a,a,b,b,A,A,b,b,a,a,B,B,A,B,B,a,a,b,b,A,A,b,b,a,a,B] [A,B,A,A,b,b,a,a,B,B,a,a,b,b,A,A,B,A,A,b,b,a,a,B,B,a,a,b,b,A,b,a,b,a,b,a,a,b,a,B] 1 true false 10 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,b,b,a,b,A,b,A,A,B,B,a,a,B,B,A,A,b,A,b,a,b,b] [b,A,B,A,A,B,A,B,A,A,B,A,b,A,b,b,a,a,B,B,a,a,b,b,A] 1 true true 17 (by decide) (by decide +kernel))
    have e := (ce ([A,B,A,A,b,b,a,a,B,B,a,a,b,b,A,A,B,A,A,b,b,a,a,B,B,a,a,b,b,A,b,a,b,a,b,a,a,b,a,B] ++ [b,A,B,A,A,B,A,B,A,A,B,A,b,A,b,b,a,a,B,B,a,a,b,b,A]) [B,A,A,b,b,a,a,B,B,a,a,b,b,A,A,B,A,A,b,b,a,a,B,B,a,a,b,b,A,b,A,B,A,b,A,b,b,a,a,B,B,a,a,b,b,A,A] 1 (by decide +kernel)).symm.trans (oe [a,b,a,B,a,B,B,A,A,b,b,A,A,B,B,a,a,b,a,a,B,B,A,A,b,b,A,A,B,B,a,a,b,a,a,B,B,A,A,b,b,A,A,B,B,a,B] [B,A,A,b,b,a,a,B,B,a,a,b,b,A,A,B,A,A,b,b,a,a,B,B,a,a,b,b,A,b,A,B,A,b,A,b,b,a,a,B,B,a,a,b,b,A,A] 1 false true 14 (by decide) (by decide +kernel))
    exact j.mp (right (e.mpr node297_9) (i.mpr node297_7))
  have node297_16 : Law [a,b,a,b,b,a,b,A,b,A,b,b,a,b,b,A,A,B,B,A,B,B,a,a,b,b,a,a,B,a,b,b,a,b,b] := by
    have i := (oe [a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,A,b,A,A,b,A,A,b,A,B,a,a,B] [A,A,b,A,A,b,A,B,a,a,B,a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,A,b] 1 false false 17 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,b,b,a,b,A,b,A,A,B,B,a,a,B,B,A,A,b,A,b,a,b,b] [B,a,B,A,B,B,a,a,B,B,A,A,b,A,A,B,B,A,A,b,A,A,B,B,a,a,B,B,A] 2 false true 10 (by decide) (by decide +kernel))
    have e := (ce ([A,A,b,A,A,b,A,B,a,a,B,a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,A,b] ++ [B,a,B,A,B,B,a,a,B,B,A,A,b,A,A,B,B,A,A,b,A,A,B,B,a,a,B,B,A]) [b,A,A,b,A,B,a,a,B,a,b,a,b,b,A,A,b,A,A,b,A,A,B,B,A,A,b,A,A,B,B,a,a,B,B,a,a] 2 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,a,b,A,b,A,b,b,a,b,b,A,A,B,B,A,B,B,a,a,b,b,a,a,B,a,b,b,a,b,b] [b,A,A,b,A,B,a,a,B,a,b,a,b,b,A,A,b,A,A,b,A,A,B,B,A,A,b,A,A,B,B,a,a,B,B,a,a] 3 false false 17 (by decide) (by decide +kernel))
    exact e.mp (both (i.mpr node297_1) (j.mpr node297_15))
  have node297_17 : Law [a,b,a,b,b,a,b,b,a,B,a,a,b,b,a,a,B,B,A,B,B,A,A,b,b,a,b,a,B,a,B,a,a,b,b] := by
    have e := (fe [a,b,a,b,b,a,b,A,b,A,b,b,a,b,b,A,A,B,B,A,B,B,a,a,b,b,a,a,B,a,b,b,a,b,b] [B,a,B,a,b,a,b,b,A,A,B,B,A,B,B,a,a,b,b,a,a,B,a,b,b,a,b,b,a,b,a,b,b,a,a] 6 [a,B] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,a,b,b,a,B,a,a,b,b,a,a,B,B,A,B,B,A,A,b,b,a,b,a,B,a,B,a,a,b,b] [B,a,B,a,b,a,b,b,A,A,B,B,A,B,B,a,a,b,b,a,a,B,a,b,b,a,b,b,a,b,a,b,b,a,a] 4 false true 4 (by decide) (by decide +kernel))
    exact e.mp node297_16
  have node297_18 : Law [a,b,a,b,b,A,A,B,B,a,a,B,A,b,A,B,A,A,B,a,a,B,B,a,b,b,a,B,B,a,a,B,a,B] := by
    have i := (oe [a,b,a,b,b,A,A,B,B,a,a,B,A,b,A,B,A,A,B,a,a,B,B,a,b,b,a,B,B,a,a,B,a,B] [a,a,B,A,b,A,B,A,A,B,a,a,B,B,a,b,b,a,B,B,a,a,B,a,B,a,b,a,b,b,A,A,B,B] 1 false false 9 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,b,b,a,b,b,a,B,a,a,b,b,a,a,B,B,A,B,B,A,A,b,b,a,b,a,B,a,B,a,a,b,b] [b,b,a,a,B,B,A,B,A,b,A,b,A,A,B,B,A,B,A,B,B,A,B,B,A,b,A,A,B,B,A,A,b,b,a] 4 false false 19 (by decide) (by decide +kernel))
    have e := (ce ([a,a,B,A,b,A,B,A,A,B,a,a,B,B,a,b,b,a,B,B,a,a,B,a,B,a,b,a,b,b,A,A,B,B] ++ [b,b,a,a,B,B,A,B,A,b,A,b,A,A,B,B,A,B,A,B,B,A,B,B,A,b,A,A,B,B,A,A,b,b,a]) [B,A,b,A,B,A,A,B,a,a,B,B,a,b,b,a,b,A,B,A,B,B,A,B,B,A,b,A,A,B,B,A,A,b,b,A,A] 2 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,a,b,b,a,B,a,a,b,b,a,a,B,B,a,a,b,a,B,a,b,a,a,b,A,A,b,b,A,B,B,A,B] [B,A,b,A,B,A,A,B,a,a,B,B,a,b,b,a,b,A,B,A,B,B,A,B,B,A,b,A,A,B,B,A,A,b,b,A,A] 4 false false 20 (by decide) (by decide +kernel))
    exact i.mp (left (e.mpr node297_14) (j.mpr node297_17))
  have node297_19 : Law [a,b,a,b,b,A,A,B,B,A,A,b,b,a,a,B,a,B,a,B,A,b,A,A,b,A,B,a,a,B] := by
    have e := (fe [a,b,a,b,b,A,A,B,B,A,A,b,b,a,a,B,a,B,a,B,A,b,A,A,b,A,B,a,a,B] [b,A,b,A,A,b,A,A,b,A,B,a,a,B,a,b,a,b,b,A,A,B,B,A,A,b,b,a] 15 [A,b] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,A,b,A,A,b,A,A,b,A,B,a,a,B] [b,A,b,A,A,b,A,A,b,A,B,a,a,B,a,b,a,b,b,A,A,B,B,A,A,b,b,a] 1 false false 14 (by decide) (by decide +kernel))
    exact e.mpr node297_1
  have node297_20 : Law [a,b,a,b,a,b,b,a,b,b,a,b,b,A,A,B,B,a,a,B,B,A,A,b,b,a,b,b,A,A,B,B,A,B,B,a,a,b,b,a,a,B] := by
    have e := (fe [a,b,a,b,a,b,b,a,b,b,a,b,b,A,A,B,B,a,a,B,B,A,A,b,b,a,b,b,A,A,B,B,A,B,B,a,a,b,b,a,a,B] [B,A,B,B,a,a,B,B,a,a,B,B,A,A,b,b,a,b,b,A,A,B,B,A,B,B,a,a,b,b,a,a,B,a,b,a] 4 [B,B,A] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,A,A,B,B,A,A,b,b,a,a,B,a,B,a,B,A,b,A,A,b,A,B,a,a,B] [B,A,B,B,a,a,B,B,a,a,B,B,A,A,b,b,a,b,b,A,A,B,B,A,B,B,a,a,b,b,a,a,B,a,b,a] 2 false false 10 (by decide) (by decide +kernel))
    exact e.mpr node297_19
  have node297_21 : Law [a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,b,a,a,B,B,A,B,B,a,a,b,b,A,A,b,b,a,a,B,B,A,B,B,A,B] := by
    have e := (fe [a,b,a,b,a,b,b,a,b,b,a,b,b,A,A,B,B,a,a,B,B,A,A,b,b,a,b,b,A,A,B,B,A,B,B,a,a,b,b,a,a,B] [A,B,A,b,a,b,b,a,b,b,A,A,B,B,a,a,B,B,A,A,b,b,a,b,b,A,A,B,B,A,B,B,a,a,b,b,a,a,B,B] 0 [B,A] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,b,a,a,B,B,A,B,B,a,a,b,b,A,A,b,b,a,a,B,B,A,B,B,A,B] [A,B,A,b,a,b,b,a,b,b,A,A,B,B,a,a,B,B,A,A,b,b,a,b,b,A,A,B,B,A,B,B,a,a,b,b,a,a,B,B] 1 false true 37 (by decide) (by decide +kernel))
    exact e.mp node297_20
  have node297_22 : Law [a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,b,A,b,A,b,A,b,a,B,a,B,a,a,B] := by
    have e := (fe [a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,b,A,b,A,b,A,b,a,B,a,B,a,a,B] [a,B,a,a,B,a,B,a,a,B,a,b,a,b,b,A,A,B,B,A,A,b,b,a,b] 16 [B,a] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,a,B,a,a,B,a,B,a,a,B] [a,B,a,a,B,a,B,a,a,B,a,b,a,b,b,A,A,B,B,A,A,b,b,a,b] 1 false false 15 (by decide) (by decide +kernel))
    exact e.mpr h
  have node297_23 : Law [a,b,A,A,b,A,B,a,B,A,b,A,A,b,A,b,b,A,A,b,b,A,A,B,B,a,a,B,B,a,a,B,B] := by
    have i := (oe [a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,b,a,a,B,B,A,B,B,a,a,b,b,A,A,b,b,a,a,B,B,A,B,B,A,B] [a,a,B,B,A,B,B,a,a,b,b,A,A,b,b,a,a,B,B,A,B,B,A,B,a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,b] 1 false false 16 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,b,A,b,A,b,A,b,a,B,a,B,a,a,B] [B,B,A,B,B,a,a,b,b,a,a,B,B,A,B,A,b,A,A,b,A,b,A,B,a,B,a,B,a] 1 false true 13 (by decide) (by decide +kernel))
    have e := (ce ([a,a,B,B,A,B,B,a,a,b,b,A,A,b,b,a,a,B,B,A,B,B,A,B,a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,b] ++ [B,B,A,B,B,a,a,b,b,a,a,B,B,A,B,A,b,A,A,b,A,b,A,B,a,B,a,B,a]) [B,B,A,B,B,a,a,b,b,A,A,b,b,a,a,B,B,A,B,B,a,a,b,A,b,A,B,a,B,a,B,A,A] 2 (by decide +kernel)).symm.trans (oe [a,b,A,A,b,A,B,a,B,A,b,A,A,b,A,b,b,A,A,b,b,A,A,B,B,a,a,B,B,a,a,B,B] [B,B,A,B,B,a,a,b,b,A,A,b,b,a,a,B,B,A,B,B,a,a,b,A,b,A,B,a,B,a,B,A,A] 3 false false 2 (by decide) (by decide +kernel))
    exact e.mp (both (i.mpr node297_21) (j.mpr node297_22))
  have node297_24 : Law [a,b,a,b,b,A,A,B,B,a,a,B,A,b,A,B,a,B,a,B,A,A,B,a,B,A,B] := by
    have i := (oe [a,b,a,b,b,A,A,B,B,a,a,B,B,A,A,b,b,a,b,b,A,A,B,B,a,a,B,B,A,A,b,b,a,b,a,B,A,B] [a,b,a,a,B,B,A,A,b,b,A,A,B,B,a,a,b,a,a,B,B,A,A,b,b,A,A,B,B,a,a,b,a,b,A,B,A,b] 1 true false 1 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,b,b,A,A,B,B,a,a,B,A,b,A,B,a,B,a,B,A,A,B,a,B,A,B] [B,a,b,a,B,A,B,A,A,b,b,a,a,B,B,a,b,A,b,a,B,a,B,a,b,b,a] 4 true false 23 (by decide) (by decide +kernel))
    have e := (ce ([a,b,a,a,B,B,A,A,b,b,A,A,B,B,a,a,b,a,a,B,B,A,A,b,b,A,A,B,B,a,a,b,a,b,A,B,A,b] ++ [B,a,b,a,B,A,B,A,A,b,b,a,a,B,B,a,b,A,b,a,B,a,B,a,b,b,a]) [b,a,a,B,B,A,A,b,b,A,A,B,B,a,a,b,a,a,B,B,A,b,A,b,a,B,a,B,a,b,b,a,a] 1 (by decide +kernel)).symm.trans (oe [a,b,A,A,b,A,B,a,B,A,b,A,A,b,A,b,b,A,A,b,b,A,A,B,B,a,a,B,B,a,a,B,B] [b,a,a,B,B,A,A,b,b,A,A,B,B,a,a,b,a,a,B,B,A,b,A,b,a,B,a,B,a,b,b,a,a] 2 true false 4 (by decide) (by decide +kernel))
    exact j.mp (right (e.mpr node297_23) (i.mpr node297_8))
  have node297_25 : Law [a,b,b,a,B,B,a,a,B,B,a,B,B,a,a,B,B,a,b,b,a,B,A,A,b,A,A,B] := by
    have i := (oe [a,b,a,b,b,A,A,B,B,a,a,B,A,b,A,B,a,B,a,B,A,A,B,a,B,A,B] [A,B,a,b,a,b,b,A,A,B,B,a,a,B,A,b,A,B,a,B,a,B,A,A,B,a,B] 1 false false 25 (by decide) (by decide +kernel))
    have j := (oe [a,b,b,a,B,B,a,a,B,B,a,B,B,a,a,B,B,a,b,b,a,B,A,A,b,A,A,B] [b,A,b,a,a,b,A,b,a,a,B,a,a,B,B,a,b,b,a,B,B,a,a,B,a,a] 2 false false 5 (by decide) (by decide +kernel))
    have e := (ce ([A,B,a,b,a,b,b,A,A,B,B,a,a,B,A,b,A,B,a,B,a,B,A,A,B,a,B] ++ [b,A,b,a,a,b,A,b,a,a,B,a,a,B,B,a,b,b,a,B,B,a,a,B,a,a]) [B,a,b,a,b,b,A,A,B,B,a,a,B,A,b,A,B,A,A,B,a,a,B,B,a,b,b,a,B,B,a,a,B,a] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,A,A,B,B,a,a,B,A,b,A,B,A,A,B,a,a,B,B,a,b,b,a,B,B,a,a,B,a,B] [B,a,b,a,b,b,A,A,B,B,a,a,B,A,b,A,B,A,A,B,a,a,B,B,a,b,b,a,B,B,a,a,B,a] 1 false false 33 (by decide) (by decide +kernel))
    exact j.mp (right (e.mpr node297_18) (i.mpr node297_24))
  have node297_26 : Law [a,b,b,a,B,B,a,a,B,B,a,B,A,A,B,a,B,A,A,B,a,B,B,a,a,B,B] := by
    have e := (fe [a,b,b,a,B,B,a,a,B,B,a,B,B,a,a,B,B,a,b,b,a,B,A,A,b,A,A,B] [A,A,b,b,A,b,b,A,A,b,b,A,b,b,A,A,B,a,B,A,A,b,A,A,B,a,B] 3 [b,b,A,A,b,b,A] 2 (by decide +kernel)).symm.trans (oe [a,b,b,a,B,B,a,a,B,B,a,B,A,A,B,a,B,A,A,B,a,B,B,a,a,B,B] [A,A,b,b,A,b,b,A,A,b,b,A,b,b,A,A,B,a,B,A,A,b,A,A,B,a,B] 2 false true 3 (by decide) (by decide +kernel))
    exact e.mp node297_25
  have node297_27 : Law [a,b,a,a,B,a,a,B,a,a,b,A,A,b,A,A,b,b,a,B,a,b,b,A,b,b,a,B] := by
    have e := (fe [a,b,a,a,B,a,a,B,a,a,b,A,A,b,A,A,b,b,a,B,a,b,b,A,b,b,a,B] [A,A,b,A,A,b,b,A,A,b,A,A,b,b,a,B,a,b,b,A,b,b,a,B,a,b,b] 2 [b,A,A] 1 (by decide +kernel)).symm.trans (oe [a,b,b,a,B,B,a,a,B,B,a,B,A,A,B,a,B,A,A,B,a,B,B,a,a,B,B] [A,A,b,A,A,b,b,A,A,b,A,A,b,b,a,B,a,b,b,A,b,b,a,B,a,b,b] 2 true false 10 (by decide) (by decide +kernel))
    exact e.mpr node297_26
  have node297_28 : Law [a,b,a,b,b,A,A,B,B,A,A,b,b,A,A,B,B,A,A,b,b,a,b,a,B,A,B,a,B,A,B] := by
    have i := (oe [a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,b,a,a,B,B,A,B,B,a,a,b,b,A,A,b,b,a,a,B,B,A,B,B,A,B] [a,b,b,a,a,B,B,A,B,B,a,a,b,b,A,A,b,b,a,a,B,B,A,B,B,A,B,a,b,a,b,b,A,A,B,B,A,A,b,b] 1 false false 13 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,b,b,A,A,B,B,A,A,b,b,A,A,B,B,A,A,b,b,a,b,a,B,A,B,a,B,A,B] [B,B,a,a,b,b,a,a,B,B,A,B,A,b,a,b,A,b,a,b,A,B,A,B,B,a,a,b,b,a,a] 1 false true 18 (by decide) (by decide +kernel))
    have e := (ce ([a,b,b,a,a,B,B,A,B,B,a,a,b,b,A,A,b,b,a,a,B,B,A,B,B,A,B,a,b,a,b,b,A,A,B,B,A,A,b,b] ++ [B,B,a,a,b,b,a,a,B,B,A,B,A,b,a,b,A,b,a,b,A,B,A,B,B,a,a,b,b,a,a]) [b,b,a,a,B,B,A,B,B,a,a,b,b,A,A,b,b,a,a,B,B,A,B,A,b,a,b,A,B,A,B,B,a,a,b,b,A,A] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,A,A,B,B,a,a,B,B,A,A,b,b,a,b,b,A,A,B,B,a,a,B,B,A,A,b,b,a,b,a,B,A,B] [b,b,a,a,B,B,A,B,B,a,a,b,b,A,A,b,b,a,a,B,B,A,B,A,b,a,b,A,B,A,B,B,a,a,b,b,A,A] 1 false true 14 (by decide) (by decide +kernel))
    exact j.mp (right (e.mpr node297_8) (i.mpr node297_21))
  have node297_29 : Law [a,b,a,B,a,b,a,B,a,a,B,a,a,b,b,A,A,b,b,a,a,b,b,A,A,b,b,a,a,B,a,a,B] := by
    have e := (fe [a,b,a,B,a,b,a,B,a,a,B,a,a,b,b,A,A,b,b,a,a,b,b,A,A,b,b,a,a,B,a,a,B] [a,a,B,B,A,A,B,B,a,a,B,B,A,A,B,B,a,a,b,b,a,a,B,a,b,a,B,a,b,a,B,a,a,b,b] 11 [B,B,a,a,B,B,A,A] 2 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,A,A,B,B,A,A,b,b,A,A,B,B,A,A,b,b,a,b,a,B,A,B,a,B,A,B] [a,a,B,B,A,A,B,B,a,a,B,B,A,A,B,B,a,a,b,b,a,a,B,a,b,a,B,a,b,a,B,a,a,b,b] 2 false false 19 (by decide) (by decide +kernel))
    exact e.mpr node297_28
  have node297_30 : Law [a,b,a,b,A,A,B,B,A,A,b,b,a,b,b,a,b,A,b,a,b,A,b,A,A,B,B,A,B,B,a,a,b,b,a,a,B] := by
    have i := (oe [a,b,a,B,a,b,a,B,a,a,B,a,a,b,b,A,A,b,b,a,a,b,b,A,A,b,b,a,a,B,a,a,B] [A,b,a,b,A,b,b,A,b,b,a,a,B,B,a,a,b,b,a,a,B,B,a,a,b,b,A,b,b,A,b,a,b] 1 true false 3 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,a,B,a,a,B,a,B,a,a,B] [B,A,B,a,B,B,a,B,a,B,B,a,B,A,B,A,A,b,b,a,a,b,b,A,A] 1 true true 22 (by decide) (by decide +kernel))
    have e := (ce ([A,b,a,b,A,b,b,A,b,b,a,a,B,B,a,a,b,b,a,a,B,B,a,a,b,b,A,b,b,A,b,a,b] ++ [B,A,B,a,B,B,a,B,a,B,B,a,B,A,B,A,A,b,b,a,a,b,b,A,A]) [b,a,b,A,b,b,A,b,b,a,a,B,B,a,a,b,b,a,a,B,B,a,a,b,a,B,B,a,B,A,B,A,A,b,b,a,a,b,b,a,a] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,A,A,B,B,A,A,b,b,a,b,b,a,b,A,b,a,b,A,b,A,A,B,B,A,B,B,a,a,b,b,a,a,B] [b,a,b,A,b,b,A,b,b,a,a,B,B,a,a,b,b,a,a,B,B,a,a,b,a,B,B,a,B,A,B,A,A,b,b,a,a,b,b,a,a] 2 true false 8 (by decide) (by decide +kernel))
    exact e.mp (both (i.mpr node297_29) (j.mpr h))
  have node297_31 : Law [a,b,a,b,a,a,B,B,A,A,B,B,a,a,b,a,a,b,b,A,b,A,B,A,b,A,B,A,A,B,A,A,b,b,a,a,B,B] := by
    have e := (fe [a,b,a,b,a,a,B,B,A,A,B,B,a,a,b,a,a,b,b,A,b,A,B,A,b,A,B,A,A,B,A,A,b,b,a,a,B,B] [A,B,A,B,a,B,B,A,A,B,B,a,a,b,a,a,b,b,A,b,A,B,A,b,A,B,A,A,B,A,A,b,b,a,a,b,b] 0 [B,A] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,A,A,B,B,A,A,b,b,a,b,b,a,b,A,b,a,b,A,b,A,A,B,B,A,B,B,a,a,b,b,a,a,B] [A,B,A,B,a,B,B,A,A,B,B,a,a,b,a,a,b,b,A,b,A,B,A,b,A,B,A,A,B,A,A,b,b,a,a,b,b] 1 true true 33 (by decide) (by decide +kernel))
    exact e.mpr node297_30
  have node297_32 : Law [a,b,a,B,a,b,a,B,a,a,B,a,a,b,b,A,A,b,b,A,B,B,a,a,B,B,a,a,B,B,A,B,a,a,B] := by
    have e := (fe [a,b,a,B,a,b,a,B,a,a,B,a,a,b,b,A,A,b,b,A,B,B,a,a,B,B,a,a,B,B,A,B,a,a,B] [b,b,A,A,b,b,a,a,B,a,a,B,a,b,a,B,a,b,a,B,a,a,B,a,a,b,b,A,A,b,b,a,a] 20 [A,A,b,b] 2 (by decide +kernel)).symm.trans (oe [a,b,a,B,a,b,a,B,a,a,B,a,a,b,b,A,A,b,b,a,a,b,b,A,A,b,b,a,a,B,a,a,B] [b,b,A,A,b,b,a,a,B,a,a,B,a,b,a,B,a,b,a,B,a,a,B,a,a,b,b,A,A,b,b,a,a] 1 false false 21 (by decide) (by decide +kernel))
    exact e.mpr node297_29
  have node297_33 : Law [a,b,a,B,B,a,a,b,b,A,A,B,A,A,B,A,b,A,B,B,a,B,B,A,b,A,B,A,A,B,A,A,b,b,a,a,B,B] := by
    have i := (oe [a,b,a,b,a,a,B,B,A,A,B,B,a,a,b,a,a,b,b,A,b,A,B,A,b,A,B,A,A,B,A,A,b,b,a,a,B,B] [A,B,a,B,A,B,B,A,B,B,a,a,b,b,A,A,b,a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,b,a,a,B,a,B] 1 true false 22 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,B,a,b,a,B,a,a,B,a,a,b,b,A,A,b,b,A,B,B,a,a,B,B,a,a,B,B,A,B,a,a,B] [b,A,b,A,A,B,B,A,B,B,a,a,b,b,a,a,B,B,a,a,b,b,a,a,B,B,A,B,B,A,B,a,B,A,A,b,A] 2 false false 27 (by decide) (by decide +kernel))
    have e := (ce ([A,B,a,B,A,B,B,A,B,B,a,a,b,b,A,A,b,a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,b,a,a,B,a,B] ++ [b,A,b,A,A,B,B,A,B,B,a,a,b,b,a,a,B,B,a,a,b,b,a,a,B,B,A,B,B,A,B,a,B,A,A,b,A]) [B,a,B,A,B,B,A,B,B,a,a,b,b,A,A,b,a,b,A,A,b,b,a,a,B,B,A,B,B,A,B,a,B,A,A,b,A,A] 1 (by decide +kernel)).symm.trans (oe [a,b,a,B,B,a,a,b,b,A,A,B,A,A,B,A,b,A,B,B,a,B,B,A,b,A,B,A,A,B,A,A,b,b,a,a,B,B] [B,a,B,A,B,B,A,B,B,a,a,b,b,A,A,b,a,b,A,A,b,b,a,a,B,B,A,B,B,A,B,a,B,A,A,b,A,A] 1 true false 23 (by decide) (by decide +kernel))
    exact e.mp (both (i.mpr node297_31) (j.mpr node297_32))
  have node297_34 : Law [a,b,a,B,B,a,a,b,b,A,A,B,B,a,a,B,a,a,b,A,A,b,A,A,b,A,A,B,A,A,b,b,a,a,B,B] := by
    have i := (oe [a,b,a,a,B,a,a,B,a,a,b,A,A,b,A,A,b,b,a,B,a,b,b,A,b,b,a,B] [a,a,b,A,b,a,a,B,a,a,b,A,b,a,b,b,A,b,b,A,b,b,a,B,B,a,B,B] 1 true false 16 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,B,B,a,a,b,b,A,A,B,B,a,a,B,a,a,b,A,A,b,A,A,b,A,A,B,A,A,b,b,a,a,B,B] [b,b,A,b,b,A,B,B,a,B,B,a,a,b,b,A,A,B,B,a,a,B,A,B,a,a,B,B,A,A,b,b,a,b,b,A] 1 true true 12 (by decide) (by decide +kernel))
    have e := (ce ([a,a,b,A,b,a,a,B,a,a,b,A,b,a,b,b,A,b,b,A,b,b,a,B,B,a,B,B] ++ [b,b,A,b,b,A,B,B,a,B,B,a,a,b,b,A,A,B,B,a,a,B,A,B,a,a,B,B,A,A,b,b,a,b,b,A]) [a,b,A,b,a,a,B,a,a,b,A,b,a,b,b,a,b,b,A,A,B,B,a,a,B,A,B,a,a,B,B,A,A,b,b,a,b,b] 1 (by decide +kernel)).symm.trans (oe [a,b,a,B,B,a,a,b,b,A,A,B,A,A,B,A,b,A,B,B,a,B,B,A,b,A,B,A,A,B,A,A,b,b,a,a,B,B] [a,b,A,b,a,a,B,a,a,b,A,b,a,b,b,a,b,b,A,A,B,B,a,a,B,A,B,a,a,B,B,A,A,b,b,a,b,b] 1 true true 11 (by decide) (by decide +kernel))
    exact j.mp (right (e.mpr node297_33) (i.mpr node297_27))
  have node297_35 : Law [a,b,a,B,B,a,a,b,b,A,A,B,B,a,a,B,A,B,a,a,B,B,A,A,b,b,a,a,B,B] := by
    have e := (fe [a,b,a,B,B,a,a,b,b,A,A,B,B,a,a,B,a,a,b,A,A,b,A,A,b,A,A,B,A,A,b,b,a,a,B,B] [B,a,a,B,B,A,A,b,b,a,a,B,B,a,b,a,B,B,a,a,b,b,A,A,B,B,a,a,B,A] 18 [a,a,B] 2 (by decide +kernel)).symm.trans (oe [a,b,a,B,B,a,a,b,b,A,A,B,B,a,a,B,A,B,a,a,B,B,A,A,b,b,a,a,B,B] [B,a,a,B,B,A,A,b,b,a,a,B,B,a,b,a,B,B,a,a,b,b,A,A,B,B,a,a,B,A] 1 false false 17 (by decide) (by decide +kernel))
    exact e.mp node297_34
  exact node297_35

#print axioms implies297

theorem suffices297 (h : holds Free.x Free.y "0110100101011010011010010101101001" "1001010110100110011001101001010110") : Finite Free.B :=
  free_row266.mpr (mark266.mpr (implies297 (mark297.mp h)))
#print axioms suffices297
end Burnside5.Burnside.Shlepkin.PairLaw
