import Proof33
namespace Burnside5.Burnside.Shlepkin.PairLaw
open Letter
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem mark25 : holds Free.x Free.y "01011010010110011010011010011001" "10010101101010010101100110100110" ↔
    Law [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b,a,a,B,a,a,b,b] := by
  refine (paired [a,a,b,b,a,a,b,a,b,b,a,b,b,a,b,a,B,A,B,B,A,B,A,A,A,B,B,B,A,A,A,B] _ _ (by decide +kernel)).trans ?_
  refine (ce [a,a,b,b,a,a,b,a,b,b,a,b,b,a,b,a,B,A,B,B,A,B,A,A,A,B,B,B,A,A,A,B] [a,a,b,b,a,a,b,a,b,b,a,b,b,a,b,a,B,A,B,B,A,B,a,a,b,b,a,a,B] 0 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,B,B,A,A,b,A,A,b,A,A,B,B] [a,a,b,b,a,a,b,a,b,b,a,b,b,a,b,a,B,A,B,B,A,B,a,a,b,b,a,a,B] 3 false true 23 (by decide) (by decide +kernel)).trans ?_
  refine (fe [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,B,B,A,A,b,A,A,b,A,A,B,B] [a,a,B,a,a,b,b,a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b] 21 [B,a,a] 1 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b,a,a,B,a,a,b,b] [a,a,B,a,a,b,b,a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b] 1 false false 21 (by decide) (by decide +kernel)).trans ?_
  exact Iff.rfl

theorem implies25 (h : Law [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b,a,a,B,a,a,b,b]) :
    Law [a,b,a,B,B,a,a,b,b,A,A,B,B,a,a,B,A,B,a,a,B,B,A,A,b,b,a,a,B,B] := by
  have node25_1 : Law [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,B,B,A,A,b,A,A,b,A,A,B,B] := by
    have e := (fe [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,B,B,A,A,b,A,A,b,A,A,B,B] [a,a,B,a,a,b,b,a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b] 21 [B,a,a] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b,a,a,B,a,a,b,b] [a,a,B,a,a,b,b,a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b] 1 false false 21 (by decide) (by decide +kernel))
    exact e.mpr h
  have node25_2 : Law [a,b,a,b,b,a,b,a,b,b,a,b,A,b,A,A,B,B,a,a,b,b,a,a,B,a,a,B,a,a,B] := by
    have e := (fe [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,B,B,A,A,b,A,A,b,A,A,B,B] [A,B,A,B,B,A,B,A,B,B,A,B,a,B,a,a,b,b,A,A,B,B,A,A,b,A,A,b,A,A,b] 0 [B,B,A,B,A] 2 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,a,b,a,b,b,a,b,A,b,A,A,B,B,a,a,b,b,a,a,B,a,a,B,a,a,B] [A,B,A,B,B,A,B,A,B,B,A,B,a,B,a,a,b,b,A,A,B,B,A,A,b,A,A,b,A,A,b] 4 false false 0 (by decide) (by decide +kernel))
    exact e.mp node25_1
  have node25_3 : Law [a,b,a,b,b,a,b,a,b,b,a,a,B,a,B,a,B,A,B,B,a,a,b,b,a,a,B,a,a,B,a,a,B] := by
    have e := (fe [a,b,a,b,b,a,b,a,b,b,a,a,B,a,B,a,B,A,B,B,a,a,b,b,a,a,B,a,a,B,a,a,B] [b,A,b,A,A,B,B,a,a,b,b,a,a,B,a,a,B,a,a,B,a,b,a,b,b,a,b,a,b,b,a] 12 [A,b] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,a,b,a,b,b,a,b,A,b,A,A,B,B,a,a,b,b,a,a,B,a,a,B,a,a,B] [b,A,b,A,A,B,B,a,a,b,b,a,a,B,a,a,B,a,a,B,a,b,a,b,b,a,b,a,b,b,a] 1 false false 11 (by decide) (by decide +kernel))
    exact e.mpr node25_2
  have node25_4 : Law [a,b,a,b,b,a,b,b,a,B,B,a,b,b,a,b,b,a,b,a,B,a,a,b,b,A,A,b,b,a,a,B] := by
    have i := (oe [a,b,a,b,b,a,b,a,b,b,a,a,B,a,B,a,B,A,B,B,a,a,b,b,a,a,B,a,a,B,a,a,B] [a,B,a,B,A,B,B,a,a,b,b,a,a,B,a,a,B,a,a,B,a,b,a,b,b,a,b,a,b,b,a,a,B] 1 false false 13 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,B,B,A,A,b,A,A,b,A,A,B,B] [b,A,A,B,B,A,B,A,B,B,A,B,A,b,b,a,a,B,a,a,B,a,a,b,b,a,a,B,B,A,A] 1 false true 18 (by decide) (by decide +kernel))
    have e := (ce ([a,B,a,B,A,B,B,a,a,b,b,a,a,B,a,a,B,a,a,B,a,b,a,b,b,a,b,a,b,b,a,a,B] ++ [b,A,A,B,B,A,B,A,B,B,A,B,A,b,b,a,a,B,a,a,B,a,a,b,b,a,a,B,B,A,A]) [B,a,B,A,B,B,a,a,b,b,a,a,B,a,a,B,a,a,b,a,a,B,a,a,B,a,a,b,b,a,a,B,B,A] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,a,b,b,a,B,B,a,b,b,a,b,b,a,b,a,B,a,a,b,b,A,A,b,b,a,a,B] [B,a,B,A,B,B,a,a,b,b,a,a,B,a,a,B,a,a,b,a,a,B,a,a,B,a,a,b,b,a,a,B,B,A] 2 false false 28 (by decide) (by decide +kernel))
    exact e.mp (both (i.mpr node25_3) (j.mpr node25_1))
  have node25_5 : Law [a,b,a,B,a,a,b,b,A,A,b,b,a,a,B,a,b,a,B,A,B,B,A,b,b,A,B,B,A,b,b,A,B,B,A,B] := by
    have e := (fe [a,b,a,B,a,a,b,b,A,A,b,b,a,a,B,a,b,a,B,A,B,B,A,b,b,A,B,B,A,b,b,A,B,B,A,B] [a,b,b,a,B,B,a,b,b,a,b,b,a,b,a,B,a,a,b,b,A,A,b,b,a,a,B,a,b,a,b,b] 19 [B,B,a,b,b,a] 2 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,a,b,b,a,B,B,a,b,b,a,b,b,a,b,a,B,a,a,b,b,A,A,b,b,a,a,B] [a,b,b,a,B,B,a,b,b,a,b,b,a,b,a,B,a,a,b,b,A,A,b,b,a,a,B,a,b,a,b,b] 1 false false 5 (by decide) (by decide +kernel))
    exact e.mpr node25_4
  have node25_6 : Law [a,b,a,b,a,b,b,a,b,b,a,b,a,a,b,b,a,a,B,a,a,b,b,a,a,b,a,b,b,a,b,b] := by
    have e := (fe [a,b,a,b,a,b,b,a,b,b,a,b,a,a,b,b,a,a,B,a,a,b,b,a,a,b,a,b,b,a,b,b] [B,A,B,B,A,B,a,a,b,b,a,a,B,a,a,b,b,a,a,b,a,b,b,a,b,b,a,b,a] 4 [B,B,A] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,B,B,A,A,b,A,A,b,A,A,B,B] [B,A,B,B,A,B,a,a,b,b,a,a,B,a,a,b,b,a,a,b,a,b,b,a,b,b,a,b,a] 3 false true 10 (by decide) (by decide +kernel))
    exact e.mpr node25_1
  have node25_7 : Law [a,b,a,b,b,a,b,a,B,B,A,A,b,A,A,B,B,a,a,b,b,a,a,B,B,A,A,b,A,A,B,B] := by
    have e := (fe [a,b,a,b,a,b,b,a,b,b,a,b,a,a,b,b,a,a,B,a,a,b,b,a,a,b,a,b,b,a,b,b] [A,B,A,b,a,b,b,a,b,a,a,b,b,a,a,B,a,a,b,b,a,a,b,a,b,b,a,b] 0 [B,A] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,a,b,a,B,B,A,A,b,A,A,B,B,a,a,b,b,a,a,B,B,A,A,b,A,A,B,B] [A,B,A,b,a,b,b,a,b,a,a,b,b,a,a,B,a,a,b,b,a,a,b,a,b,b,a,b] 2 false false 19 (by decide) (by decide +kernel))
    exact e.mp node25_6
  have node25_8 : Law [a,b,a,b,b,a,b,b,a,B,B,a,b,b,a,b,A,B,A,b,a,b,b,a,b,b,A,A,B,B,a,a,B,B,A,B] := by
    have i := (oe [a,b,a,b,b,a,b,a,B,B,A,A,b,A,A,B,B,a,a,b,b,a,a,B,B,A,A,b,A,A,B,B] [A,A,B,B,a,B,B,A,A,b,b,a,a,b,b,A,A,B,B,a,B,B,A,A,b,a,b,a,a,b,a,b] 1 true false 8 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,b,b,a,b,a,b,b,a,b,A,b,A,A,B,B,a,a,b,b,a,a,B,a,a,B,a,a,B] [B,A,B,A,A,B,A,B,A,A,B,A,b,A,b,b,a,a,B,B,A,A,B,B,a,B,B,a,B,B,a] 4 true false 0 (by decide) (by decide +kernel))
    have e := (ce ([A,A,B,B,a,B,B,A,A,b,b,a,a,b,b,A,A,B,B,a,B,B,A,A,b,a,b,a,a,b,a,b] ++ [B,A,B,A,A,B,A,B,A,A,B,A,b,A,b,b,a,a,B,B,A,A,B,B,a,B,B,a,B,B,a]) [A,B,B,a,B,B,A,A,b,b,a,a,b,b,A,A,B,B,a,B,B,a,B,A,b,A,b,b,a,a,B,B,A,A,B,B,a,B,B,a,B,B] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,a,b,b,a,B,B,a,b,b,a,b,A,B,A,b,a,b,b,a,b,b,A,A,B,B,a,a,B,B,A,B] [A,B,B,a,B,B,A,A,b,b,a,a,b,b,A,A,B,B,a,B,B,a,B,A,b,A,b,b,a,a,B,B,A,A,B,B,a,B,B,a,B,B] 3 true false 12 (by decide) (by decide +kernel))
    exact e.mp (both (i.mpr node25_7) (j.mpr node25_2))
  have node25_9 : Law [a,b,a,B,a,a,b,b,A,A,b,b,A,A,b,b,a,b,b,A,A,B,B,a,a,B,B,A,B,a,b,a,B,A,B,B,A,B] := by
    have i := (oe [a,b,a,b,b,a,b,b,a,B,B,a,b,b,a,b,A,B,A,b,a,b,b,a,b,b,A,A,B,B,a,a,B,B,A,B] [a,b,b,a,b,b,A,A,B,B,a,a,B,B,A,B,a,b,a,b,b,a,b,b,a,B,B,a,b,b,a,b,A,B,A,b] 1 false false 20 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,B,a,a,b,b,A,A,b,b,a,a,B,a,b,a,B,A,B,B,A,b,b,A,B,B,A,b,b,A,B,B,A,B] [B,a,b,a,B,A,B,B,A,b,b,A,B,B,A,b,b,A,B,B,A,B,a,b,a,B,a,a,b,b,A,A,b,b,a,a] 1 false false 14 (by decide) (by decide +kernel))
    have e := (ce ([a,b,b,a,b,b,A,A,B,B,a,a,B,B,A,B,a,b,a,b,b,a,b,b,a,B,B,a,b,b,a,b,A,B,A,b] ++ [B,a,b,a,B,A,B,B,A,b,b,A,B,B,A,b,b,A,B,B,A,B,a,b,a,B,a,a,b,b,A,A,b,b,a,a]) [b,b,a,b,b,A,A,B,B,a,a,B,B,A,B,a,b,a,B,A,B,B,A,B,a,b,a,B,a,a,b,b,A,A,b,b,A,A] 1 (by decide +kernel)).symm.trans (oe [a,b,a,B,a,a,b,b,A,A,b,b,A,A,b,b,a,b,b,A,A,B,B,a,a,B,B,A,B,a,b,a,B,A,B,B,A,B] [b,b,a,b,b,A,A,B,B,a,a,B,B,A,B,a,b,a,B,A,B,B,A,B,a,b,a,B,a,a,b,b,A,A,b,b,A,A] 1 false false 14 (by decide) (by decide +kernel))
    exact e.mp (both (i.mpr node25_8) (j.mpr node25_5))
  have node25_10 : Law [a,b,a,B,A,B,B,a,a,B,B,A,A,b,b,A,A,B,B,a,a,B,B,A,B,a,b,a,B,A,B,B,A,B] := by
    have e := (fe [a,b,a,B,a,a,b,b,A,A,b,b,A,A,b,b,a,b,b,A,A,B,B,a,a,B,B,A,B,a,b,a,B,A,B,B,A,B] [B,B,a,a,B,B,A,A,b,b,A,A,B,B,a,a,B,B,A,B,a,b,a,B,A,B,B,A,B,a,b,a,B,A] 6 [a,a,B,B] 2 (by decide +kernel)).symm.trans (oe [a,b,a,B,A,B,B,a,a,B,B,A,A,b,b,A,A,B,B,a,a,B,B,A,B,a,b,a,B,A,B,B,A,B] [B,B,a,a,B,B,A,A,b,b,A,A,B,B,a,a,B,B,A,B,a,b,a,B,A,B,B,A,B,a,b,a,B,A] 1 false false 5 (by decide) (by decide +kernel))
    exact e.mp node25_9
  have node25_11 : Law [a,b,a,b,b,A,A,B,B,A,A,b,b,a,a,B,a,a,b,b,A,A,B,B,A,A,b,b,a,a,B,a,a,b,b,A,A,B,B,A,A,b,b,a,b,a,B] := by
    have e := (fe [a,b,a,B,A,B,B,a,a,B,B,A,A,b,b,A,A,B,B,a,a,B,B,A,B,a,b,a,B,A,B,B,A,B] [b,A,B,A,b,a,b,b,a,b,A,B,A,b,a,b,b,a,b,A,B,A,b,A,A,B,B,A,A,b,b,A,A,B,B,A,A] 21 [a,b,A,B,A,b,a,b,b] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,A,A,B,B,A,A,b,b,a,a,B,a,a,b,b,A,A,B,B,A,A,b,b,a,a,B,a,a,b,b,A,A,B,B,A,A,b,b,a,b,a,B] [b,A,B,A,b,a,b,b,a,b,A,B,A,b,a,b,b,a,b,A,B,A,b,A,A,B,B,A,A,b,b,A,A,B,B,A,A] 2 false true 8 (by decide) (by decide +kernel))
    exact e.mp node25_10
  have node25_12 : Law [a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,a,B,a,a,B,a,B,a,a,B] := by
    have i := (oe [a,b,a,B,a,a,b,b,A,A,b,b,A,A,b,b,a,b,b,A,A,B,B,a,a,B,B,A,B,a,b,a,B,A,B,B,A,B] [a,a,B,B,A,B,a,b,a,B,A,B,B,A,B,a,b,a,B,a,a,b,b,A,A,b,b,A,A,b,b,a,b,b,A,A,B,B] 1 false false 23 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,a,B,a,a,B,a,B,a,a,B] [b,b,a,a,B,B,A,B,B,a,a,B,B,A,B,B,a,a,b,b,a,a,B,a,b,a,B,a,a] 2 false false 13 (by decide) (by decide +kernel))
    have e := (ce ([a,a,B,B,A,B,a,b,a,B,A,B,B,A,B,a,b,a,B,a,a,b,b,A,A,b,b,A,A,b,b,a,b,b,A,A,B,B] ++ [b,b,a,a,B,B,A,B,B,a,a,B,B,A,B,B,a,a,b,b,a,a,B,a,b,a,B,a,a]) [B,B,A,B,a,b,a,B,A,B,B,A,B,a,b,a,B,a,a,b,b,a,a,B,B,a,a,b,b,a,a,B,a,b,a,B,A] 2 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,A,A,B,B,A,A,b,b,a,a,B,a,a,b,b,A,A,B,B,A,A,b,b,a,a,B,a,a,b,b,A,A,B,B,A,A,b,b,a,b,a,B] [B,B,A,B,a,b,a,B,A,B,B,A,B,a,b,a,B,a,a,b,b,a,a,B,B,a,a,b,b,a,a,B,a,b,a,B,A] 2 false false 12 (by decide) (by decide +kernel))
    exact j.mp (right (e.mpr node25_11) (i.mpr node25_9))
  have node25_13 : Law [a,b,a,B,a,a,B,a,b,b,A,A,b,b,a,b,b,A,A,b,b,a,B,a,a,B] := by
    have e := (fe [a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,a,B,a,a,B,a,B,a,a,B] [A,A,b,A,b,A,A,b,A,b,A,A,b,b,a,b,b,A,A,B,B,A,A,b,b,a,b,b] 15 [b,A,A,b,A] 1 (by decide +kernel)).symm.trans (oe [a,b,a,B,a,a,B,a,b,b,A,A,b,b,a,b,b,A,A,b,b,a,B,a,a,B] [A,A,b,A,b,A,A,b,A,b,A,A,b,b,a,b,b,A,A,B,B,A,A,b,b,a,b,b] 2 false true 5 (by decide) (by decide +kernel))
    exact e.mp node25_12
  have node25_14 : Law [a,b,a,b,b,a,b,A,B,B,A,A,b,b,a,b,A,b,A,b,A,A,b,A,B,A,B,B] := by
    have i := (oe [a,b,a,b,b,a,b,a,B,B,A,A,b,A,A,B,B,a,a,b,b,a,a,B,B,A,A,b,A,A,B,B] [a,B,B,A,A,b,A,A,B,B,a,a,b,b,a,a,B,B,A,A,b,A,A,B,B,a,b,a,b,b,a,b] 1 false false 7 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,b,b,a,b,A,B,B,A,A,b,b,a,b,A,b,A,b,A,A,b,A,B,A,B,B] [B,A,B,B,A,B,A,b,b,a,b,a,B,a,a,B,a,B,a,B,A,B,B,a,a,b,b,a] 1 false true 21 (by decide) (by decide +kernel))
    have e := (ce ([a,B,B,A,A,b,A,A,B,B,a,a,b,b,a,a,B,B,A,A,b,A,A,B,B,a,b,a,b,b,a,b] ++ [B,A,B,B,A,B,A,b,b,a,b,a,B,a,a,B,a,B,a,B,A,B,B,a,a,b,b,a]) [B,B,A,A,b,A,A,B,B,a,a,b,b,a,a,B,B,A,A,b,A,b,a,B,a,a,B,a,B,a,B,A,B,B,a,a,b,b,a,a] 1 (by decide +kernel)).symm.trans (oe [a,b,a,B,a,a,b,b,A,A,b,b,A,A,b,b,a,b,b,A,A,B,B,a,a,B,B,A,B,a,b,a,B,A,B,B,A,B] [B,B,A,A,b,A,A,B,B,a,a,b,b,a,a,B,B,A,A,b,A,b,a,B,a,a,B,a,B,a,B,A,B,B,a,a,b,b,a,a] 3 false true 0 (by decide) (by decide +kernel))
    exact j.mp (right (e.mpr node25_9) (i.mpr node25_7))
  have node25_15 : Law [a,b,a,b,a,b,a,a,B,B,A,A,b,b,A,A,b,b,A,A,B,A,A,b,b,a,a,b,b,A,B,B,A,A,B,B,a,B,B,A,A,B,B] := by
    have e := (fe [a,b,a,b,a,b,a,a,B,B,A,A,b,b,A,A,b,b,A,A,B,A,A,b,b,a,a,b,b,A,B,B,A,A,B,B,a,B,B,A,A,B,B] [A,B,a,B,B,A,A,b,b,A,A,b,b,A,A,B,A,A,b,b,a,a,b,b,A,B,B,A,A,B,B,a,B,B,A,A,b,b] 0 [B,A] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,a,b,A,B,B,A,A,b,b,a,b,A,b,A,b,A,A,b,A,B,A,B,B] [A,B,a,B,B,A,A,b,b,A,A,b,b,A,A,B,A,A,b,b,a,a,b,b,A,B,B,A,A,B,B,a,B,B,A,A,b,b] 3 true false 13 (by decide) (by decide +kernel))
    exact e.mpr node25_14
  have node25_16 : Law [a,b,a,b,b,A,A,B,B,a,a,B,B,a,a,B,B,A,B,B,a,a,b,b,a,a,B,B,A,B,B,A,B,a,B,A,B] := by
    have i := (oe [a,b,a,b,b,A,A,B,B,a,a,B,B,a,a,B,B,A,B,B,a,a,b,b,a,a,B,B,A,B,B,A,B,a,B,A,B] [A,b,a,b,a,a,B,B,A,A,b,b,A,A,b,b,A,A,B,A,A,b,b,a,a,b,b,A,A,B,A,A,B,A,b,A,B] 1 true false 36 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b,a,a,B,a,a,b,b] [b,a,B,a,b,a,a,b,a,B,B,A,A,B,B,a,B,B,A,A,B,B,a,b,a,a] 2 true true 4 (by decide) (by decide +kernel))
    have e := (ce ([A,b,a,b,a,a,B,B,A,A,b,b,A,A,b,b,A,A,B,A,A,b,b,a,a,b,b,A,A,B,A,A,B,A,b,A,B] ++ [b,a,B,a,b,a,a,b,a,B,B,A,A,B,B,a,B,B,A,A,B,B,a,b,a,a]) [b,a,b,a,a,B,B,A,A,b,b,A,A,b,b,A,A,B,A,A,b,b,a,a,b,b,A,B,B,A,A,B,B,a,B,B,A,A,B,B,a,b,a] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,a,b,a,a,B,B,A,A,b,b,A,A,b,b,A,A,B,A,A,b,b,a,a,b,b,A,B,B,A,A,B,B,a,B,B,A,A,B,B] [b,a,b,a,a,B,B,A,A,b,b,A,A,b,b,A,A,B,A,A,b,b,a,a,b,b,A,B,B,A,A,B,B,a,B,B,A,A,B,B,a,b,a] 1 false false 3 (by decide) (by decide +kernel))
    exact i.mp (left (e.mpr node25_15) (j.mpr h))
  have node25_17 : Law [a,b,a,b,b,A,A,B,B,a,a,B,A,b,A,A,b,A,b,a,a,B,a,B,A,B] := by
    have i := (oe [a,b,a,b,b,A,A,B,B,a,a,B,A,b,A,A,b,A,b,a,a,B,a,B,A,B] [a,a,B,a,B,A,B,a,b,a,b,b,A,A,B,B,a,a,B,A,b,A,A,b,A,b] 1 false false 19 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,B,a,a,B,a,b,b,A,A,b,b,a,b,b,A,A,b,b,a,B,a,a,B] [B,a,B,a,a,B,a,B,a,a,B,B,A,B,B,a,a,b,b,a,a,B,B,A,B,B,a,a] 2 false false 13 (by decide) (by decide +kernel))
    have e := (ce ([a,a,B,a,B,A,B,a,b,a,b,b,A,A,B,B,a,a,B,A,b,A,A,b,A,b] ++ [B,a,B,a,a,B,a,B,a,a,B,B,A,B,B,a,a,b,b,a,a,B,B,A,B,B,a,a]) [B,a,B,A,B,a,b,a,b,b,A,A,B,B,a,a,B,B,a,a,B,B,A,B,B,a,a,b,b,a,a,B,B,A,B,B,A] 2 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,A,A,B,B,a,a,B,B,a,a,B,B,A,B,B,a,a,b,b,a,a,B,B,A,B,B,A,B,a,B,A,B] [B,a,B,A,B,a,b,a,b,b,A,A,B,B,a,a,B,B,a,a,B,B,A,B,B,a,a,b,b,a,a,B,B,A,B,B,A] 1 false false 32 (by decide) (by decide +kernel))
    exact i.mp (left (e.mpr node25_16) (j.mpr node25_13))
  have node25_18 : Law [a,b,A,A,b,b,a,a,B,B,A,B,B,a,B,a,B,a,B,a,a,b,A,b,A,A,B,a,B,a,a,B] := by
    have e := (fe [a,b,A,A,b,b,a,a,B,B,A,B,B,a,B,a,B,a,B,a,a,b,A,b,A,A,B,a,B,a,a,B] [A,b,a,b,A,b,A,A,B,a,B,a,a,B,a,b,A,A,b,b,a,a,B,B,A,B] 13 [b,A] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,A,A,B,B,a,a,B,A,b,A,A,b,A,b,a,a,B,a,B,A,B] [A,b,a,b,A,b,A,A,B,a,B,a,a,B,a,b,A,A,b,b,a,a,B,B,A,B] 1 false true 25 (by decide) (by decide +kernel))
    exact e.mpr node25_17
  have node25_19 : Law [a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,A,b,A,A,b,A,A,b,A,B,a,a,B] := by
    have e := (fe [a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,A,b,A,A,b,A,A,b,A,B,a,a,B] [a,B,a,a,B,a,B,a,a,B,a,b,a,b,b,A,A,B,B,A,A,b,b,a,b] 16 [a,a,B] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,a,B,a,a,B,a,B,a,a,B] [a,B,a,a,B,a,B,a,a,B,a,b,a,b,b,A,A,B,B,A,A,b,b,a,b] 1 false false 15 (by decide) (by decide +kernel))
    exact e.mpr node25_12
  have node25_20 : Law [a,b,a,b,b,a,b,A,b,A,A,B,B,a,a,B,B,A,A,b,A,b,a,b,b] := by
    have e := (fe [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b,a,a,B,a,a,b,b] [B,A,B,B,A,B,A,B,B,A,B,a,B,a,a,b,b,A,A,b,b,a,a,B,a] 0 [B,B,A,B,A] 3 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,a,b,A,b,A,A,B,B,a,a,B,B,A,A,b,A,b,a,b,b] [B,A,B,B,A,B,A,B,B,A,B,a,B,a,a,b,b,A,A,b,b,a,a,B,a] 1 false true 18 (by decide) (by decide +kernel))
    exact e.mp h
  have node25_21 : Law [a,b,a,b,b,a,b,A,b,A,b,b,a,b,b,A,A,B,B,A,B,B,a,a,b,b,a,a,B,a,b,b,a,b,b] := by
    have i := (oe [a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,A,b,A,A,b,A,A,b,A,B,a,a,B] [A,A,b,A,A,b,A,B,a,a,B,a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,A,b] 1 false false 17 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,b,b,a,b,A,b,A,A,B,B,a,a,B,B,A,A,b,A,b,a,b,b] [B,a,B,A,B,B,a,a,B,B,A,A,b,A,A,B,B,A,A,b,A,A,B,B,a,a,B,B,A] 2 false true 10 (by decide) (by decide +kernel))
    have e := (ce ([A,A,b,A,A,b,A,B,a,a,B,a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,A,b] ++ [B,a,B,A,B,B,a,a,B,B,A,A,b,A,A,B,B,A,A,b,A,A,B,B,a,a,B,B,A]) [b,A,A,b,A,B,a,a,B,a,b,a,b,b,A,A,b,A,A,b,A,A,B,B,A,A,b,A,A,B,B,a,a,B,B,a,a] 2 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,a,b,A,b,A,b,b,a,b,b,A,A,B,B,A,B,B,a,a,b,b,a,a,B,a,b,b,a,b,b] [b,A,A,b,A,B,a,a,B,a,b,a,b,b,A,A,b,A,A,b,A,A,B,B,A,A,b,A,A,B,B,a,a,B,B,a,a] 3 false false 17 (by decide) (by decide +kernel))
    exact e.mp (both (i.mpr node25_19) (j.mpr node25_20))
  have node25_22 : Law [a,b,a,b,a,B,A,B,a,B,a,a,b,b,A,A,b,b,a,a,B,a,B,A,B] := by
    have e := (fe [a,b,a,b,a,B,A,B,a,B,a,a,b,b,A,A,b,b,a,a,B,a,B,A,B] [A,B,A,B,B,A,B,a,B,a,a,b,b,A,A,b,b,a,a,B,a,B,A,B,B] 0 [B,A] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,a,b,A,b,A,A,B,B,a,a,B,B,A,A,b,A,b,a,b,b] [A,B,A,B,B,A,B,a,B,a,a,b,b,A,A,b,b,a,a,B,a,B,A,B,B] 1 false true 22 (by decide) (by decide +kernel))
    exact e.mpr node25_20
  have node25_23 : Law [a,b,a,b,a,b,b,a,b,a,b,A,B,A,b,A,b,b,a,a,B,B,a,a,b,b,A,b,b] := by
    have e := (fe [a,b,a,b,a,b,b,a,b,a,b,A,B,A,b,A,b,b,a,a,B,B,a,a,b,b,A,b,b] [A,B,A,b,a,b,a,b,A,B,A,b,A,b,b,a,a,B,B,a,a,b,b,A,b] 0 [B,A] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,a,B,A,B,a,B,a,a,b,b,A,A,b,b,a,a,B,a,B,A,B] [A,B,A,b,a,b,a,b,A,B,A,b,A,b,b,a,a,B,B,a,a,b,b,A,b] 1 true false 22 (by decide) (by decide +kernel))
    exact e.mpr node25_22
  have node25_24 : Law [a,b,a,b,b,a,b,b,a,B,a,a,b,b,a,a,B,B,a,a,b,a,B,a,b,a,a,b,A,A,b,b,A,B,B,A,B] := by
    have i := (oe [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,B,B,A,A,b,A,A,b,A,A,B,B] [a,a,b,b,A,b,b,a,a,B,B,A,A,B,B,a,B,B,a,B,B,A,A,b,a,b,a,a,b,a,b] 1 true false 8 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,b,a,b,b,a,b,a,b,A,B,A,b,A,b,b,a,a,B,B,a,a,b,b,A,b,b] [B,A,B,A,A,B,A,B,A,b,a,b,A,b,A,A,B,B,a,a,B,B,A,A,b,A,A,B,A] 4 true false 2 (by decide) (by decide +kernel))
    have e := (ce ([a,a,b,b,A,b,b,a,a,B,B,A,A,B,B,a,B,B,a,B,B,A,A,b,a,b,a,a,b,a,b] ++ [B,A,B,A,A,B,A,B,A,b,a,b,A,b,A,A,B,B,a,a,B,B,A,A,b,A,A,B,A]) [a,b,b,A,b,b,a,a,B,B,A,A,B,B,a,B,B,a,B,B,a,a,b,a,b,A,b,A,A,B,B,a,a,B,B,A,A,b,A,A,B] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,a,b,b,a,B,a,a,b,b,a,a,B,B,a,a,b,a,B,a,b,a,a,b,A,A,b,b,A,B,B,A,B] [a,b,b,A,b,b,a,a,B,B,A,A,B,B,a,B,B,a,B,B,a,a,b,a,b,A,b,A,A,B,B,a,a,B,B,A,A,b,A,A,B] 3 true false 33 (by decide) (by decide +kernel))
    exact e.mp (both (i.mpr node25_1) (j.mpr node25_23))
  have node25_25 : Law [a,b,a,a,b,A,A,b,b,A,B,B,A,b,b,A,B,a,B,a,B,B,A,B,B,a,a,b,b,A,A,b,a,B] := by
    have i := (oe [a,b,a,a,b,A,A,b,b,A,B,B,A,b,b,A,B,a,B,a,B,B,A,B,B,a,a,b,b,A,A,b,a,B] [A,A,b,a,B,a,b,a,a,b,A,A,b,b,A,B,B,A,b,b,A,B,a,B,a,B,B,A,B,B,a,a,b,b] 1 false false 29 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,b,b,a,b,A,b,A,b,b,a,b,b,A,A,B,B,A,B,B,a,a,b,b,a,a,B,a,b,b,a,b,b] [B,B,A,A,b,b,a,b,b,A,b,A,b,a,b,b,a,b,a,b,b,a,b,b,a,B,a,a,b,b,a,a,B,B,A] 4 false true 16 (by decide) (by decide +kernel))
    have e := (ce ([A,A,b,a,B,a,b,a,a,b,A,A,b,b,A,B,B,A,b,b,A,B,a,B,a,B,B,A,B,B,a,a,b,b] ++ [B,B,A,A,b,b,a,b,b,A,b,A,b,a,b,b,a,b,a,b,b,a,b,b,a,B,a,a,b,b,a,a,B,B,A]) [b,a,B,a,b,a,a,b,A,A,b,b,A,B,B,A,B,a,b,a,b,b,a,b,b,a,B,a,a,b,b,a,a,B,B,a,a] 2 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,a,b,b,a,B,a,a,b,b,a,a,B,B,a,a,b,a,B,a,b,a,a,b,A,A,b,b,A,B,B,A,B] [b,a,B,a,b,a,a,b,A,A,b,b,A,B,B,A,B,a,b,a,b,b,a,b,b,a,B,a,a,b,b,a,a,B,B,a,a] 1 false false 20 (by decide) (by decide +kernel))
    exact i.mp (left (e.mpr node25_24) (j.mpr node25_21))
  have node25_26 : Law [a,b,b,a,B,B,a,a,B,B,A,b,b,A,A,b,b,A,A,b,b,A,b,b,a,B,A,A,b,A,A,B] := by
    have i := (oe [a,b,A,A,b,b,a,a,B,B,A,B,B,a,B,a,B,a,B,a,a,b,A,b,A,A,B,a,B,a,a,B] [a,a,B,a,b,A,A,b,b,a,a,B,B,A,B,B,a,B,a,B,a,B,a,a,b,A,b,A,A,B,a,B] 1 false false 29 (by decide) (by decide +kernel))
    have j := (oe [a,b,b,a,B,B,a,a,B,B,A,b,b,A,A,b,b,A,A,b,b,A,b,b,a,B,A,A,b,A,A,B] [b,A,b,a,a,B,a,B,A,A,b,A,A,b,b,A,B,B,A,b,b,A,A,b,a,a,b,A] 2 false true 15 (by decide) (by decide +kernel))
    have e := (ce ([a,a,B,a,b,A,A,b,b,a,a,B,B,A,B,B,a,B,a,B,a,B,a,a,b,A,b,A,A,B,a,B] ++ [b,A,b,a,a,B,a,B,A,A,b,A,A,b,b,A,B,B,A,b,b,A,A,b,a,a,b,A]) [a,B,a,b,A,A,b,b,a,a,B,B,A,B,B,a,B,a,B,A,b,b,A,B,B,A,b,b,A,A,b,a,a,b] 1 (by decide +kernel)).symm.trans (oe [a,b,a,a,b,A,A,b,b,A,B,B,A,b,b,A,B,a,B,a,B,B,A,B,B,a,a,b,b,A,A,b,a,B] [a,B,a,b,A,A,b,b,a,a,B,B,A,B,B,a,B,a,B,A,b,b,A,B,B,A,b,b,A,A,b,a,a,b] 4 false true 33 (by decide) (by decide +kernel))
    exact j.mp (right (e.mpr node25_25) (i.mpr node25_18))
  have node25_27 : Law [a,b,b,a,b,b,a,b,b,a,b,b,a,b,b] := by
    have i := (oe [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,B,B,A,A,b,A,A,b,A,A,B,B] [A,A,B,B,a,B,B,a,B,B,A,A,b,a,b,a,a,b,a,b,a,a,b,b,A,b,b,a,a,B,B] 1 true false 19 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b,a,a,B,a,a,b,b] [b,b,A,A,B,B,a,B,B,A,A,B,A,B,A,A,B,A,B,A,A,B,B,a,B,B,A,A] 1 true true 9 (by decide) (by decide +kernel))
    have e := (ce ([A,A,B,B,a,B,B,a,B,B,A,A,b,a,b,a,a,b,a,b,a,a,b,b,A,b,b,a,a,B,B] ++ [b,b,A,A,B,B,a,B,B,A,A,B,A,B,A,A,B,A,B,A,A,B,B,a,B,B,A,A]) [B,B,a,B,B,a,B,B,a,B,B,a,B,B,a] 2 (by decide +kernel)).symm.trans (oe [a,b,b,a,b,b,a,b,b,a,b,b,a,b,b] [B,B,a,B,B,a,B,B,a,B,B,a,B,B,a] 2 true true 1 (by decide) (by decide +kernel))
    exact e.mp (both (i.mpr node25_1) (j.mpr h))
  have node25_28 : Law [a,b,b,a,b,b,a,B,B,A,B,B,A,b,A,B,B,A,b,A,B,B,A,b,A,B,B,A,B,B] := by
    have e := (fe [a,b,b,a,b,b,a,B,B,A,B,B,A,b,A,B,B,A,b,A,B,B,A,b,A,B,B,A,B,B] [a,b,b,a,b,b,a,b,b,a,b,b,a,b,b] 9 [B,a,b,b,a] 1 (by decide +kernel)).symm.trans (oe [a,b,b,a,b,b,a,b,b,a,b,b,a,b,b] [a,b,b,a,b,b,a,b,b,a,b,b,a,b,b] 1 false false 0 (by decide) (by decide +kernel))
    exact e.mpr node25_27
  have node25_29 : Law [a,b,b,a,b,b,a,B,B,A,b,b,a,B,a,B,a,b,b,A,b,A,B,B,A,b,A,B,B,A,B,B] := by
    have e := (fe [a,b,b,a,b,b,a,B,B,A,b,b,a,B,a,B,a,b,b,A,b,A,B,B,A,b,A,B,B,A,B,B] [A,b,A,B,B,A,b,A,B,B,A,b,A,B,B,A,B,B,a,b,b,a,b,b,a,B,B,A,B,B] 12 [b,A] 1 (by decide +kernel)).symm.trans (oe [a,b,b,a,b,b,a,B,B,A,B,B,A,b,A,B,B,A,b,A,B,B,A,b,A,B,B,A,B,B] [A,b,A,B,B,A,b,A,B,B,A,b,A,B,B,A,B,B,a,b,b,a,b,b,a,B,B,A,B,B] 1 false false 12 (by decide) (by decide +kernel))
    exact e.mpr node25_28
  have node25_30 : Law [a,b,a,B,B,a,B,B,A,b,b,a,B,B,a,a,B,B,a,a,B,B,a,b,b,A,A,b,b,A,b,b,A,B,B,a,B,B] := by
    have e := (fe [a,b,a,B,B,a,B,B,A,b,b,a,B,B,a,a,B,B,a,a,B,B,a,b,b,A,A,b,b,A,b,b,A,B,B,a,B,B] [b,b,A,b,b,A,B,B,a,B,B,a,B,B,A,b,b,a,B,B,a,a,B,B,a,a,B,B,a,b,b,A,A,b,b,A,b,b,A,A] 33 [A,b,b] 1 (by decide +kernel)).symm.trans (oe [a,b,b,a,b,b,a,B,B,A,b,b,a,B,a,B,a,b,b,A,b,A,B,B,A,b,A,B,B,A,B,B] [b,b,A,b,b,A,B,B,a,B,B,a,B,B,A,b,b,a,B,B,a,a,B,B,a,a,B,B,a,b,b,A,A,b,b,A,b,b,A,A] 3 true false 34 (by decide) (by decide +kernel))
    exact e.mpr node25_29
  have node25_31 : Law [a,b,a,B,B,a,B,B,A,B,a,B,A,A,b,A,A,B,a,B,A,B,B,a,B,B] := by
    have i := (oe [a,b,b,a,B,B,a,a,B,B,A,b,b,A,A,b,b,A,A,b,b,A,b,b,a,B,A,A,b,A,A,B] [a,a,b,A,A,b,b,A,A,B,a,a,B,B,a,a,B,B,a,a,B,a,a,b,A,B,B,a,B,B,A,b] 1 true false 1 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,B,B,a,B,B,A,B,a,B,A,A,b,A,A,B,a,B,A,B,B,a,B,B] [B,a,b,b,A,b,b,a,B,a,b,a,a,B,a,a,B,A,B,a,a,B,a,a,b,a] 1 true true 7 (by decide) (by decide +kernel))
    have e := (ce ([a,a,b,A,A,b,b,A,A,B,a,a,B,B,a,a,B,B,a,a,B,a,a,b,A,B,B,a,B,B,A,b] ++ [B,a,b,b,A,b,b,a,B,a,b,a,a,B,a,a,B,A,B,a,a,B,a,a,b,a]) [b,A,A,b,b,A,A,B,a,a,B,B,a,a,B,B,a,a,B,A,A,b,a,a,B,a,a,B,A,B,a,a,B,a,a,b,A,A] 2 (by decide +kernel)).symm.trans (oe [a,b,a,B,B,a,B,B,A,b,b,a,B,B,a,a,B,B,a,a,B,B,a,b,b,A,A,b,b,A,b,b,A,B,B,a,B,B] [b,A,A,b,b,A,A,B,a,a,B,B,a,a,B,B,a,a,B,A,A,b,a,a,B,a,a,B,A,B,a,a,B,a,a,b,A,A] 1 true true 8 (by decide) (by decide +kernel))
    exact j.mp (right (e.mpr node25_30) (i.mpr node25_26))
  have node25_32 : Law [a,b,a,b,b,A,A,B,B,A,b,a,b,b,a,b,A,B,B,A,A,b,b,a,b,a,B] := by
    have i := (oe [a,b,a,b,b,a,b,a,B,B,A,A,b,A,A,B,B,a,a,b,b,a,a,B,B,A,A,b,A,A,B,B] [a,B,B,A,A,b,A,A,B,B,a,a,b,b,a,a,B,B,A,A,b,A,A,B,B,a,b,a,b,b,a,b] 1 false false 7 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,b,b,A,A,B,B,A,b,a,b,b,a,b,A,B,B,A,A,b,b,a,b,a,B] [B,A,B,B,A,B,a,b,b,a,a,B,B,A,B,A,b,A,B,A,B,B,a,a,b,b,a] 1 false true 11 (by decide) (by decide +kernel))
    have e := (ce ([a,B,B,A,A,b,A,A,B,B,a,a,b,b,a,a,B,B,A,A,b,A,A,B,B,a,b,a,b,b,a,b] ++ [B,A,B,B,A,B,a,b,b,a,a,B,B,A,B,A,b,A,B,A,B,B,a,a,b,b,a]) [B,B,A,A,b,A,A,B,B,a,a,b,b,a,a,B,B,A,A,b,A,A,B,B,a,a,b,b,a,a,B,B,A,B,A,b,A,B,A,B,B,a,a,b,b,a,a] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,A,A,B,B,A,A,b,b,a,a,B,a,a,b,b,A,A,B,B,A,A,b,b,a,a,B,a,a,b,b,A,A,B,B,A,A,b,b,a,b,a,B] [B,B,A,A,b,A,A,B,B,a,a,b,b,a,a,B,B,A,A,b,A,A,B,B,a,a,b,b,a,a,B,B,A,B,A,b,A,B,A,B,B,a,a,b,b,a,a] 1 false true 12 (by decide) (by decide +kernel))
    exact j.mp (right (e.mpr node25_11) (i.mpr node25_7))
  have node25_33 : Law [a,b,a,b,a,b,a,a,B,B,A,A,B,B,a,a,B,B,A,A,B,B,a,B,A,b,b,A,A,B,B,a,B,B,A,A,B,B] := by
    have e := (fe [a,b,a,b,a,b,a,a,B,B,A,A,B,B,a,a,B,B,A,A,B,B,a,B,A,b,b,A,A,B,B,a,B,B,A,A,B,B] [A,B,a,B,B,A,A,B,B,a,a,B,B,A,A,B,B,a,B,A,b,b,A,A,B,B,a,B,B,A,A,b,b] 0 [B,A] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,A,A,B,B,A,b,a,b,b,a,b,A,B,B,A,A,b,b,a,b,a,B] [A,B,a,B,B,A,A,B,B,a,a,B,B,A,A,B,B,a,B,A,b,b,A,A,B,B,a,B,B,A,A,b,b] 2 true true 24 (by decide) (by decide +kernel))
    exact e.mpr node25_32
  have node25_34 : Law [a,b,a,b,a,a,B,B,A,A,B,B,a,a,B,B,A,A,B,B,a,B,a,b,a,B,a,b,a,a,B,B,a,a,B,B] := by
    have i := (oe [a,b,a,b,a,a,B,B,A,A,B,B,a,a,B,B,A,A,B,B,a,B,a,b,a,B,a,b,a,a,B,B,a,a,B,B] [A,A,b,a,b,a,b,b,A,A,B,B,A,A,b,b,A,A,B,B,A,A,b,A,b,a,b,A,b,a,b,b,A,A,b,b] 1 true false 34 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,b,b,a,b,A,b,A,A,B,B,a,a,B,B,A,A,b,A,b,a,b,b] [B,B,a,a,B,B,A,B,a,B,A,B,B,a,a,B,B,A,A,b,A,A,B,B,A,A,b,A,A] 2 false true 3 (by decide) (by decide +kernel))
    have e := (ce ([A,A,b,a,b,a,b,b,A,A,B,B,A,A,b,b,A,A,B,B,A,A,b,A,b,a,b,A,b,a,b,b,A,A,b,b] ++ [B,B,a,a,B,B,A,B,a,B,A,B,B,a,a,B,B,A,A,b,A,A,B,B,A,A,b,A,A]) [b,a,b,a,b,b,A,A,B,B,A,A,b,b,A,A,B,B,A,A,b,A,B,a,a,B,B,A,A,b,A,A,B,B,A,A,b,a] 2 (by decide +kernel)).symm.trans (oe [a,b,a,b,a,b,a,a,B,B,A,A,B,B,a,a,B,B,A,A,B,B,a,B,A,b,b,A,A,B,B,a,B,B,A,A,B,B] [b,a,b,a,b,b,A,A,B,B,A,A,b,b,A,A,B,B,A,A,b,A,B,a,a,B,B,A,A,b,A,A,B,B,A,A,b,a] 1 true false 2 (by decide) (by decide +kernel))
    exact i.mp (left (e.mpr node25_33) (j.mpr node25_20))
  have node25_35 : Law [a,b,a,b,b,a,a,B,B,A,A,B,B,a,a,B,B,A,A,b,A,b,A,B,B,A,A,B,B,A,b,a,B,a,b,a,B] := by
    have e := (fe [a,b,a,b,a,a,B,B,A,A,B,B,a,a,B,B,A,A,B,B,a,B,a,b,a,B,a,b,a,a,B,B,a,a,B,B] [a,a,b,b,A,A,b,b,a,a,b,b,A,A,b,b,a,a,b,b,A,B,a,b,a,B,a,b,a,a,B,B,a,a,B,B,a,b,a,B,B] 4 [b,b,a,a,b,b,A,A] 2 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,a,a,B,B,A,A,B,B,a,a,B,B,A,A,b,A,b,A,B,B,A,A,B,B,A,b,a,B,a,b,a,B] [a,a,b,b,A,A,b,b,a,a,b,b,A,A,b,b,a,a,b,b,A,B,a,b,a,B,a,b,a,a,B,B,a,a,B,B,a,b,a,B,B] 2 true false 27 (by decide) (by decide +kernel))
    exact e.mp node25_34
  have node25_36 : Law [a,b,a,b,b,a,b,A,B,B,A,A,b,b,a,a,B,a,B,A,b,A,B,A,B,B] := by
    have e := (fe [a,b,a,b,b,a,b,A,B,B,A,A,b,b,a,b,A,b,A,b,A,A,b,A,B,A,B,B] [B,a,B,A,b,A,B,A,B,B,a,b,a,b,b,a,b,A,B,B,A,A,b,b,a,a] 15 [a,B] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,a,b,A,B,B,A,A,b,b,a,a,B,a,B,A,b,A,B,A,B,B] [B,a,B,A,b,A,B,A,B,B,a,b,a,b,b,a,b,A,B,B,A,A,b,b,a,a] 1 false false 16 (by decide) (by decide +kernel))
    exact e.mp node25_14
  have node25_37 : Law [a,b,a,b,a,B,A,A,b,A,A,B,B,a,a,B,B,A,A,b,A,A,B,B,A,B,A,B] := by
    have e := (fe [a,b,a,b,a,B,A,A,b,A,A,B,B,a,a,B,B,A,A,b,A,A,B,B,A,B,A,B] [A,B,A,B,B,A,A,b,A,A,B,B,a,a,B,B,A,A,b,A,A,B,B,A,B,A,B,B] 0 [B,A] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b,a,a,B,a,a,b,b] [A,B,A,B,B,A,A,b,A,A,B,B,a,a,B,B,A,A,b,A,A,B,B,A,B,A,B,B] 1 false true 25 (by decide) (by decide +kernel))
    exact e.mpr h
  have node25_38 : Law [a,b,a,b,a,B,A,A,b,A,A,B,a,B,A,B,B,a,a,B,B,A,A,b,b,A,A,B,B,A,A,b,a,B,A,B] := by
    have i := (oe [a,b,a,b,a,B,A,A,b,A,A,B,B,a,a,B,B,A,A,b,A,A,B,B,A,B,A,B] [A,B,A,B,a,b,a,b,a,B,A,A,b,A,A,B,B,a,a,B,B,A,A,b,A,A,B,B] 1 false false 24 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,b,b,a,b,A,B,B,A,A,b,b,a,a,B,a,B,A,b,A,B,A,B,B] [b,b,a,a,B,a,a,b,b,A,A,b,a,B,A,B,B,a,a,B,B,A,A,b,b,A,A,B,B,A,A,b,a,a] 2 false false 2 (by decide) (by decide +kernel))
    have e := (ce ([A,B,A,B,a,b,a,b,a,B,A,A,b,A,A,B,B,a,a,B,B,A,A,b,A,A,B,B] ++ [b,b,a,a,B,a,a,b,b,A,A,b,a,B,A,B,B,a,a,B,B,A,A,b,b,A,A,B,B,A,A,b,a,a]) [B,A,B,a,b,a,b,a,B,A,A,b,A,A,B,a,B,A,B,B,a,a,B,B,A,A,b,b,A,A,B,B,A,A,b,a] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,a,B,A,A,b,A,A,B,a,B,A,B,B,a,a,B,B,A,A,b,b,A,A,B,B,A,A,b,a,B,A,B] [B,A,B,a,b,a,b,a,B,A,A,b,A,A,B,a,B,A,B,B,a,a,B,B,A,A,b,b,A,A,B,B,A,A,b,a] 1 false false 33 (by decide) (by decide +kernel))
    exact e.mp (both (i.mpr node25_37) (j.mpr node25_36))
  have node25_39 : Law [a,b,a,b,b,a,b,b,A,A,b,b,A,A,b,a,b,A,A,b,b,a,a,B,B,A,B,B,A,B,a,B,A,A,b,A,A,B] := by
    have i := (oe [a,b,a,b,a,B,A,A,b,A,A,B,a,B,A,B,B,a,a,B,B,A,A,b,b,A,A,B,B,A,A,b,a,B,A,B] [a,a,B,B,A,A,b,b,A,A,B,B,A,A,b,a,B,A,B,a,b,a,b,a,B,A,A,b,A,A,B,a,B,A,B,B] 1 false false 17 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,b,b,a,b,b,A,A,b,b,A,A,b,a,b,A,A,b,b,a,a,B,B,A,B,B,A,B,a,B,A,A,b,A,A,B] [b,b,a,b,A,b,a,a,B,a,a,b,A,B,A,B,B,A,B,B,a,a,B,B,a,a,B,A,B,a,a,B,B,A,A,b,b,a] 4 false false 26 (by decide) (by decide +kernel))
    have e := (ce ([a,a,B,B,A,A,b,b,A,A,B,B,A,A,b,a,B,A,B,a,b,a,b,a,B,A,A,b,A,A,B,a,B,A,B,B] ++ [b,b,a,b,A,b,a,a,B,a,a,b,A,B,A,B,B,A,B,B,a,a,B,B,a,a,B,A,B,a,a,B,B,A,A,b,b,a]) [B,B,A,A,b,b,A,A,B,B,A,A,b,a,B,A,B,a,B,A,B,B,a,a,B,B,a,a,B,A,B,a,a,B,B,A,A,b,b,A,A] 2 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,a,a,B,B,A,A,B,B,a,a,B,B,A,A,b,A,b,A,B,B,A,A,B,B,A,b,a,B,a,b,a,B] [B,B,A,A,b,b,A,A,B,B,A,A,b,a,B,A,B,a,B,A,B,B,a,a,B,B,a,a,B,A,B,a,a,B,B,A,A,b,b,A,A] 3 false false 35 (by decide) (by decide +kernel))
    exact j.mp (right (e.mpr node25_35) (i.mpr node25_38))
  have node25_40 : Law [a,b,a,B,B,a,a,b,b,A,A,B,A,A,B,A,b,A,B,B,a,B,B,A,b,A,B,A,A,B,A,A,b,b,a,a,B,B] := by
    have e := (fe [a,b,a,B,B,a,a,b,b,A,A,B,A,A,B,A,b,A,B,B,a,B,B,A,b,A,B,A,A,B,A,A,b,b,a,a,B,B] [a,a,b,a,a,b,a,b,A,B,B,a,B,B,A,b,A,B,A,A,B,A,A,b,b,a,a,B,B,a,b,a,B,B,a,a,B,B] 9 [b,a,a] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,a,b,b,A,A,b,b,A,A,b,a,b,A,A,b,b,a,a,B,B,A,B,B,A,B,a,B,A,A,b,A,A,B] [a,a,b,a,a,b,a,b,A,B,B,a,B,B,A,b,A,B,A,A,B,A,A,b,b,a,a,B,B,a,b,a,B,B,a,a,B,B] 4 true true 30 (by decide) (by decide +kernel))
    exact e.mpr node25_39
  have node25_41 : Law [a,b,a,B,B,a,a,b,b,A,A,B,B,a,a,B,A,B,a,a,B,B,A,A,b,b,a,a,B,B] := by
    have i := (oe [a,b,a,B,B,a,B,B,A,B,a,B,A,A,b,A,A,B,a,B,A,B,B,a,B,B] [a,B,B,A,B,a,B,A,A,b,A,A,B,a,B,A,B,B,a,B,B,a,b,a,B,B] 1 false false 5 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,B,B,a,a,b,b,A,A,B,B,a,a,B,A,B,a,a,B,B,A,A,b,b,a,a,B,B] [b,b,A,B,A,b,b,A,A,B,B,a,a,b,b,A,A,b,a,b,A,A,b,b,a,a,B,B,A,A] 1 false true 25 (by decide) (by decide +kernel))
    have e := (ce ([a,B,B,A,B,a,B,A,A,b,A,A,B,a,B,A,B,B,a,B,B,a,b,a,B,B] ++ [b,b,A,B,A,b,b,A,A,B,B,a,a,b,b,A,A,b,a,b,A,A,b,b,a,a,B,B,A,A]) [B,B,A,B,a,B,A,A,b,A,A,B,a,B,A,B,B,A,B,B,a,a,b,b,A,A,b,a,b,A,A,b,b,a,a,B,B,A] 1 (by decide +kernel)).symm.trans (oe [a,b,a,B,B,a,a,b,b,A,A,B,A,A,B,A,b,A,B,B,a,B,B,A,b,A,B,A,A,B,A,A,b,b,a,a,B,B] [B,B,A,B,a,B,A,A,b,A,A,B,a,B,A,B,B,A,B,B,a,a,b,b,A,A,b,a,b,A,A,b,b,a,a,B,B,A] 1 true false 12 (by decide) (by decide +kernel))
    exact j.mp (right (e.mpr node25_40) (i.mpr node25_31))
  exact node25_41

#print axioms implies25

theorem suffices25 (h : holds Free.x Free.y "01011010010110011010011010011001" "10010101101010010101100110100110") : Finite Free.B :=
  free_row266.mpr (mark266.mpr (implies25 (mark25.mp h)))
#print axioms suffices25
end Burnside5.Burnside.Shlepkin.PairLaw
