import Proof33
namespace Burnside5.Burnside.Shlepkin.PairLaw
open Letter
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem mark1846 : holds Free.x Free.y "010110100110011010011010010101101001" "101001010110100110010101101001100110" ↔
    Law [a,b,a,b,a,a,b,b,a,a,B,B,A,B,B,A,B,a,b,b,a,a,B,B,a,a,B,B,A,B,a,a,B] := by
  refine (paired [a,a,b,b,a,b,a,b,b,a,b,b,a,a,a,b,b,a,B,A,B,A,B,B,A,A,A,B,A,B,B,A,A,A,B,B] _ _ (by decide +kernel)).trans ?_
  refine (ce [a,a,b,b,a,b,a,b,b,a,b,b,a,a,a,b,b,a,B,A,B,A,B,B,A,A,A,B,A,B,B,A,A,A,B,B] [a,a,b,b,a,b,a,b,b,a,b,b,A,A,b,b,a,B,A,B,A,B,B,a,a,B,A,B,B,a,a,B,B] 0 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,a,a,B,B,a,b,a,a,B,B,a,a,B,B,A,A,B,A,B,A,A,B,A,A,b,b,A,A,B] [a,a,b,b,a,b,a,b,b,a,b,b,A,A,b,b,a,B,A,B,A,B,B,a,a,B,A,B,B,a,a,B,B] 4 true false 16 (by decide) (by decide +kernel)).trans ?_
  refine (fe [a,b,a,b,a,a,B,B,a,b,a,a,B,B,a,a,B,B,A,A,B,A,B,A,A,B,A,A,b,b,A,A,B] [A,B,A,B,a,B,B,a,b,a,a,B,B,a,a,B,B,A,A,B,A,B,A,A,B,A,A,b,b,A,A,B,B] 0 [B,A] 1 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,a,a,b,b,A,A,b,b,a,b,b,a,b,a,b,b,a,a,B,B,a,a,B,B,A,B,a,a,B] [A,B,A,B,a,B,B,a,b,a,a,B,B,a,a,B,B,A,A,B,A,B,A,A,B,A,A,b,b,A,A,B,B] 1 true true 29 (by decide) (by decide +kernel)).trans ?_
  refine (fe [a,b,a,b,a,a,b,b,A,A,b,b,a,b,b,a,b,a,b,b,a,a,B,B,a,a,B,B,A,B,a,a,B] [B,B,A,B,B,A,B,a,b,b,a,a,B,B,a,a,B,B,A,B,a,a,B,a,b,a,b,a,a,b,b,a,a] 10 [A,B,B] 1 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,a,a,b,b,a,a,B,B,A,B,B,A,B,a,b,b,a,a,B,B,a,a,B,B,A,B,a,a,B] [B,B,A,B,B,A,B,a,b,b,a,a,B,B,a,a,B,B,A,B,a,a,B,a,b,a,b,a,a,b,b,a,a] 1 false false 10 (by decide) (by decide +kernel)).trans ?_
  exact Iff.rfl

theorem implies1846 (h : Law [a,b,a,b,a,a,b,b,a,a,B,B,A,B,B,A,B,a,b,b,a,a,B,B,a,a,B,B,A,B,a,a,B]) :
    Law [a,b,a,B,B,a,a,b,b,A,A,B,B,a,a,B,A,B,a,a,B,B,A,A,b,b,a,a,B,B] := by
  have node1846_1 : Law [a,b,a,b,a,a,b,b,a,a,B,B,A,B,B,A,B,a,B,A,A,b,b,A,A,b,b,a,a,B,a,a,B] := by
    have e := (fe [a,b,a,b,a,a,b,b,a,a,B,B,A,B,B,A,B,a,b,b,a,a,B,B,a,a,B,B,A,B,a,a,B] [A,A,b,b,A,A,b,b,a,a,B,a,a,B,a,b,a,b,a,a,b,b,a,a,B,B,A,B,B,A,B,a,B] 20 [b,b,A,A] 2 (by decide +kernel)).symm.trans (oe [a,b,a,b,a,a,b,b,a,a,B,B,A,B,B,A,B,a,B,A,A,b,b,A,A,b,b,a,a,B,a,a,B] [A,A,b,b,A,A,b,b,a,a,B,a,a,B,a,b,a,b,a,a,b,b,a,a,B,B,A,B,B,A,B,a,B] 1 false false 19 (by decide) (by decide +kernel))
    exact e.mp h
  have node1846_2 : Law [a,b,a,B,a,b,a,B,a,a,B,a,a,b,b,A,A,b,b,a,a,b,b,A,A,b,b,a,a,B,a,a,B] := by
    have i := (oe [a,b,a,b,a,a,b,b,a,a,B,B,A,B,B,A,B,a,B,A,A,b,b,A,A,b,b,a,a,B,a,a,B] [a,b,b,a,a,b,b,A,A,B,A,A,B,A,b,A,B,B,a,a,B,B,a,a,b,b,A,b,b,A,b,a,b] 1 true false 3 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,b,a,a,b,b,a,a,B,B,A,B,B,A,B,a,B,A,A,b,b,A,A,b,b,a,a,B,a,a,B] [B,A,B,a,B,B,a,B,B,A,A,b,b,A,A,b,A,b,A,B,A,A,B,A,A,b,b,a,a,b,b,a,a] 2 true false 8 (by decide) (by decide +kernel))
    have e := (ce ([a,b,b,a,a,b,b,A,A,B,A,A,B,A,b,A,B,B,a,a,B,B,a,a,b,b,A,b,b,A,b,a,b] ++ [B,A,B,a,B,B,a,B,B,A,A,b,b,A,A,b,A,b,A,B,A,A,B,A,A,b,b,a,a,b,b,a,a]) [b,b,a,a,b,b,A,A,B,A,A,B,A,b,A,B,A,b,A,B,A,A,B,A,A,b,b,a,a,b,b,A,A] 1 (by decide +kernel)).symm.trans (oe [a,b,a,B,a,b,a,B,a,a,B,a,a,b,b,A,A,b,b,a,a,b,b,A,A,b,b,a,a,B,a,a,B] [b,b,a,a,b,b,A,A,B,A,A,B,A,b,A,B,A,b,A,B,A,A,B,A,A,b,b,a,a,b,b,A,A] 2 true false 8 (by decide) (by decide +kernel))
    exact e.mp (both (i.mpr node1846_1) (j.mpr node1846_1))
  have node1846_3 : Law [a,b,a,b,b,A,A,B,B,A,A,b,b,A,A,B,B,A,A,b,b,a,b,a,B,A,B,a,B,A,B] := by
    have e := (fe [a,b,a,B,a,b,a,B,a,a,B,a,a,b,b,A,A,b,b,a,a,b,b,A,A,b,b,a,a,B,a,a,B] [a,a,B,B,A,A,B,B,a,a,B,B,A,A,B,B,a,a,b,b,a,a,B,a,b,a,B,a,b,a,B,a,a,b,b] 11 [B,B,a,a,B,B,A,A] 2 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,A,A,B,B,A,A,b,b,A,A,B,B,A,A,b,b,a,b,a,B,A,B,a,B,A,B] [a,a,B,B,A,A,B,B,a,a,B,B,A,A,B,B,a,a,b,b,a,a,B,a,b,a,B,a,b,a,B,a,a,b,b] 2 false false 19 (by decide) (by decide +kernel))
    exact e.mp node1846_2
  have node1846_4 : Law [a,b,a,b,b,a,b,b,A,A,b,b,a,a,B,B,a,a,b,b,a,a,B,B,A,B,B,A,B,a,B,A,B] := by
    have e := (fe [a,b,a,B,a,b,a,B,a,a,B,a,a,b,b,A,A,b,b,a,a,b,b,A,A,b,b,a,a,B,a,a,B] [A,b,A,A,b,A,A,B,B,A,A,b,b,a,a,b,b,A,A,b,b,a,a,B,a,a,B,a,b,a,B,a,b] 7 [A,A,b] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,a,b,b,A,A,b,b,a,a,B,B,a,a,b,b,a,a,B,B,A,B,B,A,B,a,B,A,B] [A,b,A,A,b,A,A,B,B,A,A,b,b,a,a,b,b,A,A,b,b,a,a,B,a,a,B,a,b,a,B,a,b] 2 false true 22 (by decide) (by decide +kernel))
    exact e.mp node1846_2
  have node1846_5 : Law [a,b,a,b,a,b,b,A,A,B,B,A,A,b,b,A,A,B,B,a,a,B,B,a,a,B,B,A,A,b,b,A,A,B,B,A,A,b,b] := by
    have i := (oe [a,b,a,b,b,A,A,B,B,A,A,b,b,A,A,B,B,A,A,b,b,a,b,a,B,A,B,a,B,A,B] [A,A,B,B,A,A,b,b,A,A,B,B,A,A,b,b,a,b,a,B,A,B,a,B,A,B,a,b,a,b,b] 1 false false 5 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,b,b,a,b,b,A,A,b,b,a,a,B,B,a,a,b,b,a,a,B,B,A,B,B,A,B,a,B,A,B] [B,B,A,B,A,b,a,b,A,b,a,b,b,a,b,b,A,A,B,B,A,A,b,b,A,A,B,B,a,a,B,B,A] 1 false true 28 (by decide) (by decide +kernel))
    have e := (ce ([A,A,B,B,A,A,b,b,A,A,B,B,A,A,b,b,a,b,a,B,A,B,a,B,A,B,a,b,a,b,b] ++ [B,B,A,B,A,b,a,b,A,b,a,b,b,a,b,b,A,A,B,B,A,A,b,b,A,A,B,B,a,a,B,B,A]) [B,B,A,A,b,b,A,A,B,B,A,A,b,b,a,b,a,b,a,b,b,A,A,B,B,A,A,b,b,A,A,B,B,a,a,B,B,a,a] 2 (by decide +kernel)).symm.trans (oe [a,b,a,b,a,b,b,A,A,B,B,A,A,b,b,A,A,B,B,a,a,B,B,a,a,B,B,A,A,b,b,A,A,B,B,A,A,b,b] [B,B,A,A,b,b,A,A,B,B,A,A,b,b,a,b,a,b,a,b,b,A,A,B,B,A,A,b,b,A,A,B,B,a,a,B,B,a,a] 1 false false 25 (by decide) (by decide +kernel))
    exact e.mp (both (i.mpr node1846_3) (j.mpr node1846_4))
  have node1846_6 : Law [a,b,a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,b,A,A,b,b,a,b,b,A,A,B,B,A,A,b,b] := by
    have e := (fe [a,b,a,b,a,b,b,A,A,B,B,A,A,b,b,A,A,B,B,a,a,B,B,a,a,B,B,A,A,b,b,A,A,B,B,A,A,b,b] [b,b,A,A,b,b,a,b,b,A,A,B,B,A,A,b,b,a,b,a,b,a,b,b,A,A,B,B,A,A,b,b,a] 17 [A,A,b,b] 2 (by decide +kernel)).symm.trans (oe [a,b,a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,b,A,A,b,b,a,b,b,A,A,B,B,A,A,b,b] [b,b,A,A,b,b,a,b,b,A,A,B,B,A,A,b,b,a,b,a,b,a,b,b,A,A,B,B,A,A,b,b,a] 1 false false 16 (by decide) (by decide +kernel))
    exact e.mp node1846_5
  have node1846_7 : Law [a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,a,B,a,a,B,a,B,a,a,B] := by
    have e := (fe [a,b,a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,b,A,A,b,b,a,b,b,A,A,B,B,A,A,b,b] [A,B,A,b,A,A,B,B,A,A,b,b,a,b,b,A,A,b,b,a,b,b,A,A,B,B,A,A,b] 0 [B,A] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,a,B,a,a,B,a,B,a,a,B] [A,B,A,b,A,A,B,B,A,A,b,b,a,b,b,A,A,b,b,a,b,b,A,A,B,B,A,A,b] 2 false true 19 (by decide) (by decide +kernel))
    exact e.mp node1846_6
  have node1846_8 : Law [a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,A,b,A,A,b,A,A,b,A,B,a,a,B] := by
    have e := (fe [a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,A,b,A,A,b,A,A,b,A,B,a,a,B] [a,B,a,a,B,a,B,a,a,B,a,b,a,b,b,A,A,B,B,A,A,b,b,a,b] 16 [a,a,B] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,a,B,a,a,B,a,B,a,a,B] [a,B,a,a,B,a,B,a,a,B,a,b,a,b,b,A,A,B,B,A,A,b,b,a,b] 1 false false 15 (by decide) (by decide +kernel))
    exact e.mpr node1846_7
  have node1846_9 : Law [a,b,a,b,a,b,b,a,b,A,b,a,b,b,a,b,b,A,A,B,B,A,A,b,b,A,A,B,B,a,a,B,B,A,B] := by
    have e := (fe [a,b,a,b,a,b,b,a,b,A,b,a,b,b,a,b,b,A,A,B,B,A,A,b,b,A,A,B,B,a,a,B,B,A,B] [A,B,A,b,a,b,A,b,a,b,b,a,b,b,A,A,B,B,A,A,b,b,A,A,B,B,a,a,B,B,A,B,B] 0 [B,A] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,a,b,b,A,A,b,b,a,a,B,B,a,a,b,b,a,a,B,B,A,B,B,A,B,a,B,A,B] [A,B,A,b,a,b,A,b,a,b,b,a,b,b,A,A,B,B,A,A,b,b,A,A,B,B,a,a,B,B,A,B,B] 1 false true 30 (by decide) (by decide +kernel))
    exact e.mpr node1846_4
  have node1846_10 : Law [a,b,a,B,a,b,a,B,a,a,B,a,a,b,b,A,A,b,b,A,B,B,a,a,B,B,a,a,B,B,A,B,a,a,B] := by
    have i := (oe [a,b,a,b,a,a,b,b,a,a,B,B,A,B,B,A,B,a,B,A,A,b,b,A,A,b,b,a,a,B,a,a,B] [a,b,b,a,a,b,b,A,A,B,A,A,B,A,b,A,B,B,a,a,B,B,a,a,b,b,A,b,b,A,b,a,b] 1 true false 3 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,b,a,a,b,b,a,a,B,B,A,B,B,A,B,a,b,b,a,a,B,B,a,a,B,B,A,B,a,a,B] [B,A,B,a,B,B,a,B,B,A,A,b,b,A,B,a,B,a,B,B,A,A,B,A,A,b,b,a,a,b,b,a,a] 2 true false 8 (by decide) (by decide +kernel))
    have e := (ce ([a,b,b,a,a,b,b,A,A,B,A,A,B,A,b,A,B,B,a,a,B,B,a,a,b,b,A,b,b,A,b,a,b] ++ [B,A,B,a,B,B,a,B,B,A,A,b,b,A,B,a,B,a,B,B,A,A,B,A,A,b,b,a,a,b,b,a,a]) [b,b,a,a,b,b,A,A,B,A,A,B,A,b,A,B,B,a,B,a,B,a,B,B,A,A,B,A,A,b,b,a,a,b,b,A,A] 1 (by decide +kernel)).symm.trans (oe [a,b,a,B,a,b,a,B,a,a,B,a,a,b,b,A,A,b,b,A,B,B,a,a,B,B,a,a,B,B,A,B,a,a,B] [b,b,a,a,b,b,A,A,B,A,A,B,A,b,A,B,B,a,B,a,B,a,B,B,A,A,B,A,A,b,b,a,a,b,b,A,A] 2 true false 8 (by decide) (by decide +kernel))
    exact e.mp (both (i.mpr node1846_1) (j.mpr h))
  have node1846_11 : Law [a,b,a,B,a,b,A,b,a,b,b,A,A,b,b,A,A,b,b,a,B,B,a,a,B,B,A,A,b,A,b,a,B] := by
    have e := (fe [a,b,a,B,a,b,a,B,a,a,B,a,a,b,b,A,A,b,b,A,B,B,a,a,B,B,a,a,B,B,A,B,a,a,B] [B,A,b,A,B,A,b,A,B,a,B,a,a,b,b,A,A,b,b,A,B,B,a,a,B,B,a,a,B,B,A,B,a] 0 [b,A,B,A] 2 (by decide +kernel)).symm.trans (oe [a,b,a,B,a,b,A,b,a,b,b,A,A,b,b,A,A,b,b,a,B,B,a,a,B,B,A,A,b,A,b,a,B] [B,A,b,A,B,A,b,A,B,a,B,a,a,b,b,A,A,b,b,A,B,B,a,a,B,B,a,a,B,B,A,B,a] 1 false true 27 (by decide) (by decide +kernel))
    exact e.mp node1846_10
  have node1846_12 : Law [a,b,a,b,b,a,b,A,b,a,b,b,A,A,b,b,A,A,b,b,a,a,B,a,B,a,B,a,a,b,b] := by
    have i := (oe [a,b,a,B,a,b,A,b,a,b,b,A,A,b,b,A,A,b,b,a,B,B,a,a,B,B,A,A,b,A,b,a,B] [A,A,b,b,A,A,B,B,a,B,a,b,A,b,a,b,A,b,a,B,a,b,a,a,B,B,a,a,B,B,a,a,b] 1 true false 20 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,b,b,a,b,A,b,a,b,b,A,A,b,b,A,A,b,b,a,a,B,a,B,a,B,a,a,b,b] [B,A,A,b,b,A,A,b,b,A,A,B,A,b,A,b,A,b,b,a,a,B,B,a,a,b,b,A,b,b,a,a,b,b,A] 3 true true 1 (by decide) (by decide +kernel))
    have e := (ce ([A,A,b,b,A,A,B,B,a,B,a,b,A,b,a,b,A,b,a,B,a,b,a,a,B,B,a,a,B,B,a,a,b] ++ [B,A,A,b,b,A,A,b,b,A,A,B,A,b,A,b,A,b,b,a,a,B,B,a,a,b,b,A,b,b,a,a,b,b,A]) [b,b,A,A,B,B,a,B,a,b,A,b,a,b,A,b,b,A,b,b,a,a,B,B,a,a,b,b,A,b,b,a,a,b,b,a,a] 2 (by decide +kernel)).symm.trans (oe [a,b,a,b,a,b,b,a,b,A,b,a,b,b,a,b,b,A,A,B,B,A,A,b,b,A,A,B,B,a,a,B,B,A,B] [b,b,A,A,B,B,a,B,a,b,A,b,a,b,A,b,b,A,b,b,a,a,B,B,a,a,b,b,A,b,b,a,a,b,b,a,a] 3 true true 35 (by decide) (by decide +kernel))
    exact j.mp (right (e.mpr node1846_9) (i.mpr node1846_11))
  have node1846_13 : Law [a,b,a,b,b,a,b,A,b,A,A,B,B,a,a,B,B,A,B,a,B,a,B,a,a,b,b] := by
    have e := (fe [a,b,a,b,b,a,b,A,b,a,b,b,A,A,b,b,A,A,b,b,a,a,B,a,B,a,B,a,a,b,b] [B,B,a,a,B,B,A,B,a,B,a,B,a,a,b,b,a,b,a,b,b,a,b,A,b,A,A] 10 [a,a,B,B] 2 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,a,b,A,b,A,A,B,B,a,a,B,B,A,B,a,B,a,B,a,a,b,b] [B,B,a,a,B,B,A,B,a,B,a,B,a,a,b,b,a,b,a,b,b,a,b,A,b,A,A] 1 false false 11 (by decide) (by decide +kernel))
    exact e.mp node1846_12
  have node1846_14 : Law [a,b,a,b,b,a,b,b,a,B,a,a,b,b,a,a,B,B,A,B,B,A,A,b,b,a,b,a,B,a,B,a,a,b,b] := by
    have i := (oe [a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,A,b,A,A,b,A,A,b,A,B,a,a,B] [a,B,B,a,B,A,b,b,A,b,a,b,a,a,B,B,A,A,B,B,a,a,b,a,B,a,B,B] 1 true false 19 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,b,b,a,b,A,b,A,A,B,B,a,a,B,B,A,B,a,B,a,B,a,a,b,b] [b,b,A,b,A,B,A,A,b,b,A,A,B,B,a,B,B,A,A,B,B,a,b,a,a,B,B,a,a,B,B,a,a] 2 true true 12 (by decide) (by decide +kernel))
    have e := (ce ([a,B,B,a,B,A,b,b,A,b,a,b,a,a,B,B,A,A,B,B,a,a,b,a,B,a,B,B] ++ [b,b,A,b,A,B,A,A,b,b,A,A,B,B,a,B,B,A,A,B,B,a,b,a,a,B,B,a,a,B,B,a,a]) [B,B,a,B,A,b,b,A,b,a,b,a,a,B,B,a,B,B,a,B,B,A,A,B,B,a,b,a,a,B,B,a,a,B,B,A,A] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,a,b,b,a,B,a,a,b,b,a,a,B,B,A,B,B,A,A,b,b,a,b,a,B,a,B,a,a,b,b] [B,B,a,B,A,b,b,A,b,a,b,a,a,B,B,a,B,B,a,B,B,A,A,B,B,a,b,a,a,B,B,a,a,B,B,A,A] 2 true true 12 (by decide) (by decide +kernel))
    exact e.mp (both (i.mpr node1846_8) (j.mpr node1846_13))
  have node1846_15 : Law [a,b,a,b,b,a,b,b,a,b,A,B,A,b,a,b,b,A,A,b,b,a,a,B,B,a,a,b,b,a,a,B,B,A,B,B,A,B] := by
    have e := (fe [a,b,a,b,b,a,b,b,a,b,A,B,A,b,a,b,b,A,A,b,b,a,a,B,B,a,a,b,b,a,a,B,B,A,B,B,A,B] [B,A,B,B,A,B,A,B,A,b,a,b,b,A,A,b,b,a,a,B,B,a,a,b,b,a,a,B,B,A,B,B,A,B,a] 2 [B,B,A] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,a,b,b,a,b,A,b,a,b,b,a,b,b,A,A,B,B,A,A,b,b,A,A,B,B,a,a,B,B,A,B] [B,A,B,B,A,B,A,B,A,b,a,b,b,A,A,b,b,a,a,B,B,a,a,b,b,a,a,B,B,A,B,B,A,B,a] 1 false true 26 (by decide) (by decide +kernel))
    exact e.mpr node1846_9
  have node1846_16 : Law [a,b,a,B,a,b,a,a,B,B,a,a,b,b,A,A,b,b,a,a,b,b,A,A,b,b,a,a,B,B,a,a,b,a,B] := by
    have e := (fe [a,b,a,B,a,b,a,B,a,a,B,a,a,b,b,A,A,b,b,a,a,b,b,A,A,b,b,a,a,B,a,a,B] [B,A,b,A,B,A,b,A,B,a,B,a,a,b,b,A,A,b,b,a,a,b,b,A,A,b,b,a,a,B,a] 0 [b,A,B,A] 2 (by decide +kernel)).symm.trans (oe [a,b,a,B,a,b,a,a,B,B,a,a,b,b,A,A,b,b,a,a,b,b,A,A,b,b,a,a,B,B,a,a,b,a,B] [B,A,b,A,B,A,b,A,B,a,B,a,a,b,b,A,A,b,b,a,a,b,b,A,A,b,b,a,a,B,a] 2 true false 14 (by decide) (by decide +kernel))
    exact e.mp node1846_2
  have node1846_17 : Law [a,b,a,b,b,a,b,b,a,b,A,B,B,A,B,a,B,A,B,B,a,a,B,B,a,a,B,B,A,B] := by
    have i := (oe [a,b,a,b,b,a,b,b,a,b,A,B,B,A,B,a,B,A,B,B,a,a,B,B,a,a,B,B,A,B] [a,a,B,B,A,B,a,b,a,b,b,a,b,b,a,b,A,B,B,A,B,a,B,A,B,B,a,a,B,B] 1 false false 24 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,B,a,b,a,a,B,B,a,a,b,b,A,A,b,b,a,a,b,b,A,A,b,b,a,a,B,B,a,a,b,a,B] [b,b,A,A,b,b,a,b,A,b,a,b,A,b,a,b,b,A,A,b,b,a,a,B,B,a,a,b,b,a,a,B,B,a,a] 1 true false 26 (by decide) (by decide +kernel))
    have e := (ce ([a,a,B,B,A,B,a,b,a,b,b,a,b,b,a,b,A,B,B,A,B,a,B,A,B,B,a,a,B,B] ++ [b,b,A,A,b,b,a,b,A,b,a,b,A,b,a,b,b,A,A,b,b,a,a,B,B,a,a,b,b,a,a,B,B,a,a]) [B,B,A,B,a,b,a,b,b,a,b,b,a,b,A,B,A,b,a,b,b,A,A,b,b,a,a,B,B,a,a,b,b,a,a,B,B,A] 2 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,a,b,b,a,b,A,B,A,b,a,b,b,A,A,b,b,a,a,B,B,a,a,b,b,a,a,B,B,A,B,B,A,B] [B,B,A,B,a,b,a,b,b,a,b,b,a,b,A,B,A,b,a,b,b,A,A,b,b,a,a,B,B,a,a,b,b,a,a,B,B,A] 1 false false 34 (by decide) (by decide +kernel))
    exact i.mp (left (e.mpr node1846_15) (j.mpr node1846_16))
  have node1846_18 : Law [a,b,a,b,b,a,b,b,A,A,b,b,a,a,B,B,a,a,b,b,a,a,B,B,a,a,b,b,A,A,b,b,A,A,b,b,A,A,b,b,a,a,B,a,B,A,B] := by
    have e := (fe [a,b,a,b,b,a,b,b,A,A,b,b,a,a,B,B,a,a,b,b,a,a,B,B,a,a,b,b,A,A,b,b,A,A,b,b,A,A,b,b,a,a,B,a,B,A,B] [B,B,A,B,a,B,A,B,a,b,a,b,b,a,b,b,A,A,b,b,a,a,B,B,a,a,b,b,a,a,B,B,A] 26 [a,a,B,B] 2 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,a,b,b,A,A,b,b,a,a,B,B,a,a,b,b,a,a,B,B,A,B,B,A,B,a,B,A,B] [B,B,A,B,a,B,A,B,a,b,a,b,b,a,b,b,A,A,b,b,a,a,B,B,a,a,b,b,a,a,B,B,A] 1 false false 25 (by decide) (by decide +kernel))
    exact e.mpr node1846_4
  have node1846_19 : Law [a,b,a,b,b,A,b,A,b,A,b,A,A,B,a,B,a,a,b,b,A,A,b,b,a,a,B,a,B,A,B] := by
    have i := (oe [a,b,a,b,b,A,b,A,b,A,b,A,A,B,a,B,a,a,b,b,A,A,b,b,a,a,B,a,B,A,B] [a,a,b,b,A,A,b,b,a,a,B,a,B,A,B,a,b,a,b,b,A,b,A,b,A,b,A,A,B,a,B] 1 false false 16 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,B,a,b,A,b,a,b,b,A,A,b,b,A,A,b,b,a,B,B,a,a,B,B,A,A,b,A,b,a,B] [b,A,b,a,a,B,a,B,a,B,a,a,b,b,A,A,b,b,a,a,B,B,a,a,b,b,a,a,B,B,a,a,b,b,A,A,b,b,a] 3 false true 11 (by decide) (by decide +kernel))
    have e := (ce ([a,a,b,b,A,A,b,b,a,a,B,a,B,A,B,a,b,a,b,b,A,b,A,b,A,b,A,A,B,a,B] ++ [b,A,b,a,a,B,a,B,a,B,a,a,b,b,A,A,b,b,a,a,B,B,a,a,b,b,a,a,B,B,a,a,b,b,A,A,b,b,a]) [b,b,A,A,b,b,a,a,B,a,B,A,B,a,b,a,b,b,a,b,b,A,A,b,b,a,a,B,B,a,a,b,b,a,a,B,B,a,a,b,b,A,A,b,b,A,A] 2 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,a,b,b,A,A,b,b,a,a,B,B,a,a,b,b,a,a,B,B,a,a,b,b,A,A,b,b,A,A,b,b,A,A,b,b,a,a,B,a,B,A,B] [b,b,A,A,b,b,a,a,B,a,B,A,B,a,b,a,b,b,a,b,b,A,A,b,b,a,a,B,B,a,a,b,b,a,a,B,B,a,a,b,b,A,A,b,b,A,A] 1 false false 34 (by decide) (by decide +kernel))
    exact i.mp (left (e.mpr node1846_18) (j.mpr node1846_11))
  have node1846_20 : Law [a,b,a,B,a,B,B,A,A,b,b,A,A,B,B,a,B,B,A,b,a,b,A,b,A,A,B,B,a,a,B,B,A,A,b,A,A,B] := by
    have i := (oe [a,b,a,b,b,A,b,A,b,A,b,A,A,B,a,B,a,a,b,b,A,A,b,b,a,a,B,a,B,A,B] [a,B,a,a,b,b,A,A,b,b,a,a,B,a,B,A,B,a,b,a,b,b,A,b,A,b,A,b,A,A,B] 1 false false 14 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,b,b,A,b,A,b,A,b,A,A,B,a,B,a,a,b,b,A,A,b,b,a,a,B,a,B,A,B] [b,a,a,B,a,B,a,B,a,B,B,A,b,A,b,b,a,a,B,B,a,a,b,b,A,b,A,B,A,b,a] 1 true false 2 (by decide) (by decide +kernel))
    have e := (ce ([a,B,a,a,b,b,A,A,b,b,a,a,B,a,B,A,B,a,b,a,b,b,A,b,A,b,A,b,A,A,B] ++ [b,a,a,B,a,B,a,B,a,B,B,A,b,A,b,b,a,a,B,B,a,a,b,b,A,b,A,B,A,b,a]) [B,a,a,b,b,A,A,b,b,a,a,B,a,B,A,B,a,b,b,A,b,b,a,a,B,B,a,a,b,b,A,b,A,B,A,b,a,a] 1 (by decide +kernel)).symm.trans (oe [a,b,a,B,a,B,B,A,A,b,b,A,A,B,B,a,B,B,A,b,a,b,A,b,A,A,B,B,a,a,B,B,A,A,b,A,A,B] [B,a,a,b,b,A,A,b,b,a,a,B,a,B,A,B,a,b,b,A,b,b,a,a,B,B,a,a,b,b,A,b,A,B,A,b,a,a] 1 false true 3 (by decide) (by decide +kernel))
    exact e.mp (both (i.mpr node1846_19) (j.mpr node1846_19))
  have node1846_21 : Law [a,b,a,b,b,a,b,b,a,B,a,a,b,b,a,a,B,B,a,a,b,a,B,a,b,a,a,b,A,A,b,b,A,B,B,A,B] := by
    have i := (oe [a,b,a,B,a,B,B,A,A,b,b,A,A,B,B,a,B,B,A,b,a,b,A,b,A,A,B,B,a,a,B,B,A,A,b,A,A,B] [A,b,a,b,A,b,A,A,B,B,a,a,B,B,A,A,b,A,A,B,a,b,a,B,a,B,B,A,A,b,b,A,A,B,B,a,B,B] 1 false false 18 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,b,b,a,b,b,a,b,A,B,B,A,B,a,B,A,B,B,a,a,B,B,a,a,B,B,A,B] [b,b,A,b,b,a,a,B,B,a,a,b,b,A,b,A,b,A,b,b,a,a,B,B,A,A,B,B,a,B,B,a,B,B,A,A] 3 true false 14 (by decide) (by decide +kernel))
    have e := (ce ([A,b,a,b,A,b,A,A,B,B,a,a,B,B,A,A,b,A,A,B,a,b,a,B,a,B,B,A,A,b,b,A,A,B,B,a,B,B] ++ [b,b,A,b,b,a,a,B,B,a,a,b,b,A,b,A,b,A,b,b,a,a,B,B,A,A,B,B,a,B,B,a,B,B,A,A]) [b,a,b,A,b,A,A,B,B,a,a,B,B,A,A,b,A,A,B,a,b,b,A,b,b,a,a,B,B,A,A,B,B,a,B,B,a,B,B,a,a] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,a,b,b,a,B,a,a,b,b,a,a,B,B,a,a,b,a,B,a,b,a,a,b,A,A,b,b,A,B,B,A,B] [b,a,b,A,b,A,A,B,B,a,a,B,B,A,A,b,A,A,B,a,b,b,A,b,b,a,a,B,B,A,A,B,B,a,B,B,a,B,B,a,a] 3 true false 14 (by decide) (by decide +kernel))
    exact e.mp (both (i.mpr node1846_20) (j.mpr node1846_17))
  have node1846_22 : Law [a,b,a,b,b,A,A,B,B,a,a,B,A,b,A,B,A,A,B,a,a,B,B,a,b,b,a,B,B,a,a,B,a,B] := by
    have i := (oe [a,b,a,b,b,A,A,B,B,a,a,B,A,b,A,B,A,A,B,a,a,B,B,a,b,b,a,B,B,a,a,B,a,B] [a,a,B,A,b,A,B,A,A,B,a,a,B,B,a,b,b,a,B,B,a,a,B,a,B,a,b,a,b,b,A,A,B,B] 1 false false 9 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,b,b,a,b,b,a,B,a,a,b,b,a,a,B,B,A,B,B,A,A,b,b,a,b,a,B,a,B,a,a,b,b] [b,b,a,a,B,B,A,B,A,b,A,b,A,A,B,B,A,B,A,B,B,A,B,B,A,b,A,A,B,B,A,A,b,b,a] 4 false false 19 (by decide) (by decide +kernel))
    have e := (ce ([a,a,B,A,b,A,B,A,A,B,a,a,B,B,a,b,b,a,B,B,a,a,B,a,B,a,b,a,b,b,A,A,B,B] ++ [b,b,a,a,B,B,A,B,A,b,A,b,A,A,B,B,A,B,A,B,B,A,B,B,A,b,A,A,B,B,A,A,b,b,a]) [B,A,b,A,B,A,A,B,a,a,B,B,a,b,b,a,b,A,B,A,B,B,A,B,B,A,b,A,A,B,B,A,A,b,b,A,A] 2 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,a,b,b,a,B,a,a,b,b,a,a,B,B,a,a,b,a,B,a,b,a,a,b,A,A,b,b,A,B,B,A,B] [B,A,b,A,B,A,A,B,a,a,B,B,a,b,b,a,b,A,B,A,B,B,A,B,B,A,b,A,A,B,B,A,A,b,b,A,A] 4 false false 20 (by decide) (by decide +kernel))
    exact i.mp (left (e.mpr node1846_21) (j.mpr node1846_14))
  have node1846_23 : Law [a,b,a,b,a,b,b,A,A,B,B,A,A,b,b,a,a,b,b,A,A,b,b,a,a,b,b,A,A,B,B,A,A,b,A,B,A,b,b] := by
    have e := (fe [a,b,a,b,a,b,b,A,A,B,B,A,A,b,b,a,a,b,b,A,A,b,b,a,a,b,b,A,A,B,B,A,A,b,A,B,A,b,b] [A,B,A,b,A,A,B,B,A,A,b,b,a,a,b,b,A,A,b,b,a,a,b,b,A,A,B,B,A,A,b,A,B,A,b] 0 [B,A] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,A,A,B,B,A,A,b,b,A,A,B,B,A,A,b,b,a,b,a,B,A,B,a,B,A,B] [A,B,A,b,A,A,B,B,A,A,b,b,a,a,b,b,A,A,b,b,a,a,b,b,A,A,B,B,A,A,b,A,B,A,b] 2 false true 25 (by decide) (by decide +kernel))
    exact e.mpr node1846_3
  have node1846_24 : Law [a,b,a,b,b,A,A,B,B,a,a,B,A,b,A,B,a,B,a,B,A,A,B,a,B,A,B] := by
    have i := (oe [a,b,a,b,a,b,b,A,A,B,B,A,A,b,b,A,A,B,B,a,a,B,B,a,a,B,B,A,A,b,b,A,A,B,B,A,A,b,b] [A,A,B,B,A,A,b,b,A,A,B,B,a,a,B,B,a,a,B,B,A,A,b,b,A,A,B,B,A,A,b,b,a,b,a,b,a,b,b] 1 false false 7 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,b,a,b,b,A,A,B,B,A,A,b,b,a,a,b,b,A,A,b,b,a,a,b,b,A,A,B,B,A,A,b,A,B,A,b,b] [B,B,A,B,A,B,A,B,B,a,a,b,b,a,a,B,B,A,A,B,B,a,a,B,B,A,A,B,B,a,a,b,b,a,a,B,a,b,a] 4 false false 37 (by decide) (by decide +kernel))
    have e := (ce ([A,A,B,B,A,A,b,b,A,A,B,B,a,a,B,B,a,a,B,B,A,A,b,b,A,A,B,B,A,A,b,b,a,b,a,b,a,b,b] ++ [B,B,A,B,A,B,A,B,B,a,a,b,b,a,a,B,B,A,A,B,B,a,a,B,B,A,A,B,B,a,a,b,b,a,a,B,a,b,a]) [A,B,B,A,A,b,b,A,A,B,B,a,a,B,B,a,a,B,B,a,B,B,a,a,B,B,A,A,B,B,a,a,b,b,a,a,B,a,b] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,A,A,B,B,a,a,B,A,b,A,B,a,B,a,B,A,A,B,a,B,A,B] [A,B,B,A,A,b,b,A,A,B,B,a,a,B,B,a,a,B,B,a,B,B,a,a,B,B,A,A,B,B,a,a,b,b,a,a,B,a,b] 2 false false 9 (by decide) (by decide +kernel))
    exact e.mp (both (i.mpr node1846_5) (j.mpr node1846_23))
  have node1846_25 : Law [a,b,b,a,B,B,a,a,B,B,a,B,B,a,a,B,B,a,b,b,a,B,A,A,b,A,A,B] := by
    have i := (oe [a,b,a,b,b,A,A,B,B,a,a,B,A,b,A,B,a,B,a,B,A,A,B,a,B,A,B] [A,B,a,b,a,b,b,A,A,B,B,a,a,B,A,b,A,B,a,B,a,B,A,A,B,a,B] 1 false false 25 (by decide) (by decide +kernel))
    have j := (oe [a,b,b,a,B,B,a,a,B,B,a,B,B,a,a,B,B,a,b,b,a,B,A,A,b,A,A,B] [b,A,b,a,a,b,A,b,a,a,B,a,a,B,B,a,b,b,a,B,B,a,a,B,a,a] 2 false false 5 (by decide) (by decide +kernel))
    have e := (ce ([A,B,a,b,a,b,b,A,A,B,B,a,a,B,A,b,A,B,a,B,a,B,A,A,B,a,B] ++ [b,A,b,a,a,b,A,b,a,a,B,a,a,B,B,a,b,b,a,B,B,a,a,B,a,a]) [B,a,b,a,b,b,A,A,B,B,a,a,B,A,b,A,B,A,A,B,a,a,B,B,a,b,b,a,B,B,a,a,B,a] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,b,A,A,B,B,a,a,B,A,b,A,B,A,A,B,a,a,B,B,a,b,b,a,B,B,a,a,B,a,B] [B,a,b,a,b,b,A,A,B,B,a,a,B,A,b,A,B,A,A,B,a,a,B,B,a,b,b,a,B,B,a,a,B,a] 1 false false 33 (by decide) (by decide +kernel))
    exact j.mp (right (e.mpr node1846_22) (i.mpr node1846_24))
  have node1846_26 : Law [a,b,b,a,B,B,a,a,B,B,a,B,A,A,B,a,B,A,A,B,a,B,B,a,a,B,B] := by
    have e := (fe [a,b,b,a,B,B,a,a,B,B,a,B,B,a,a,B,B,a,b,b,a,B,A,A,b,A,A,B] [A,A,b,b,A,b,b,A,A,b,b,A,b,b,A,A,B,a,B,A,A,b,A,A,B,a,B] 3 [b,b,A,A,b,b,A] 2 (by decide +kernel)).symm.trans (oe [a,b,b,a,B,B,a,a,B,B,a,B,A,A,B,a,B,A,A,B,a,B,B,a,a,B,B] [A,A,b,b,A,b,b,A,A,b,b,A,b,b,A,A,B,a,B,A,A,b,A,A,B,a,B] 2 false true 3 (by decide) (by decide +kernel))
    exact e.mp node1846_25
  have node1846_27 : Law [a,b,a,a,B,a,a,B,a,a,b,A,A,b,A,A,b,b,a,B,a,b,b,A,b,b,a,B] := by
    have e := (fe [a,b,a,a,B,a,a,B,a,a,b,A,A,b,A,A,b,b,a,B,a,b,b,A,b,b,a,B] [A,A,b,A,A,b,b,A,A,b,A,A,b,b,a,B,a,b,b,A,b,b,a,B,a,b,b] 2 [b,A,A] 1 (by decide +kernel)).symm.trans (oe [a,b,b,a,B,B,a,a,B,B,a,B,A,A,B,a,B,A,A,B,a,B,B,a,a,B,B] [A,A,b,A,A,b,b,A,A,b,A,A,b,b,a,B,a,b,b,A,b,b,a,B,a,b,b] 2 true false 10 (by decide) (by decide +kernel))
    exact e.mpr node1846_26
  have node1846_28 : Law [a,b,a,b,a,a,B,B,A,A,B,B,a,a,b,a,a,b,b,A,b,A,B,A,b,A,B,A,A,B,A,A,b,b,a,a,B,B] := by
    have i := (oe [a,b,a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,b,A,A,b,b,a,b,b,A,A,B,B,A,A,b,b] [a,b,a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,b,A,A,b,b,a,b,b,A,A,B,B,A,A,b,b] 1 false false 0 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,B,a,b,a,B,a,a,B,a,a,b,b,A,A,b,b,a,a,b,b,A,A,b,b,a,a,B,a,a,B] [B,B,a,a,b,b,a,a,B,B,A,B,B,A,B,a,B,A,B,a,B,A,B,B,A,B,B,a,a,b,b,a,a] 2 false false 6 (by decide) (by decide +kernel))
    have e := (ce ([a,b,a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,b,A,A,b,b,a,b,b,A,A,B,B,A,A,b,b] ++ [B,B,a,a,b,b,a,a,B,B,A,B,B,A,B,a,B,A,B,a,B,A,B,B,A,B,B,a,a,b,b,a,a]) [b,a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,b,a,a,B,a,B,A,B,a,B,A,B,B,A,B,B,a,a,b,b,A,A] 1 (by decide +kernel)).symm.trans (oe [a,b,a,b,a,a,B,B,A,A,B,B,a,a,b,a,a,b,b,A,b,A,B,A,b,A,B,A,A,B,A,A,b,b,a,a,B,B] [b,a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,b,a,a,B,a,B,A,B,a,B,A,B,B,A,B,B,a,a,b,b,A,A] 1 true false 0 (by decide) (by decide +kernel))
    exact e.mp (both (i.mpr node1846_6) (j.mpr node1846_2))
  have node1846_29 : Law [a,b,a,B,B,a,a,b,b,A,A,B,A,A,B,A,b,A,B,B,a,B,B,A,b,A,B,A,A,B,A,A,b,b,a,a,B,B] := by
    have i := (oe [a,b,a,b,a,a,B,B,A,A,B,B,a,a,b,a,a,b,b,A,b,A,B,A,b,A,B,A,A,B,A,A,b,b,a,a,B,B] [A,B,a,B,A,B,B,A,B,B,a,a,b,b,A,A,b,a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,b,a,a,B,a,B] 1 true false 22 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,B,a,b,a,B,a,a,B,a,a,b,b,A,A,b,b,A,B,B,a,a,B,B,a,a,B,B,A,B,a,a,B] [b,A,b,A,A,B,B,A,B,B,a,a,b,b,a,a,B,B,a,a,b,b,a,a,B,B,A,B,B,A,B,a,B,A,A,b,A] 2 false false 27 (by decide) (by decide +kernel))
    have e := (ce ([A,B,a,B,A,B,B,A,B,B,a,a,b,b,A,A,b,a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,b,a,a,B,a,B] ++ [b,A,b,A,A,B,B,A,B,B,a,a,b,b,a,a,B,B,a,a,b,b,a,a,B,B,A,B,B,A,B,a,B,A,A,b,A]) [B,a,B,A,B,B,A,B,B,a,a,b,b,A,A,b,a,b,A,A,b,b,a,a,B,B,A,B,B,A,B,a,B,A,A,b,A,A] 1 (by decide +kernel)).symm.trans (oe [a,b,a,B,B,a,a,b,b,A,A,B,A,A,B,A,b,A,B,B,a,B,B,A,b,A,B,A,A,B,A,A,b,b,a,a,B,B] [B,a,B,A,B,B,A,B,B,a,a,b,b,A,A,b,a,b,A,A,b,b,a,a,B,B,A,B,B,A,B,a,B,A,A,b,A,A] 1 true false 23 (by decide) (by decide +kernel))
    exact e.mp (both (i.mpr node1846_28) (j.mpr node1846_10))
  have node1846_30 : Law [a,b,a,B,B,a,a,b,b,A,A,B,B,a,a,B,a,a,b,A,A,b,A,A,b,A,A,B,A,A,b,b,a,a,B,B] := by
    have i := (oe [a,b,a,a,B,a,a,B,a,a,b,A,A,b,A,A,b,b,a,B,a,b,b,A,b,b,a,B] [a,a,b,A,b,a,a,B,a,a,b,A,b,a,b,b,A,b,b,A,b,b,a,B,B,a,B,B] 1 true false 16 (by decide) (by decide +kernel))
    have j := (oe [a,b,a,B,B,a,a,b,b,A,A,B,B,a,a,B,a,a,b,A,A,b,A,A,b,A,A,B,A,A,b,b,a,a,B,B] [b,b,A,b,b,A,B,B,a,B,B,a,a,b,b,A,A,B,B,a,a,B,A,B,a,a,B,B,A,A,b,b,a,b,b,A] 1 true true 12 (by decide) (by decide +kernel))
    have e := (ce ([a,a,b,A,b,a,a,B,a,a,b,A,b,a,b,b,A,b,b,A,b,b,a,B,B,a,B,B] ++ [b,b,A,b,b,A,B,B,a,B,B,a,a,b,b,A,A,B,B,a,a,B,A,B,a,a,B,B,A,A,b,b,a,b,b,A]) [a,b,A,b,a,a,B,a,a,b,A,b,a,b,b,a,b,b,A,A,B,B,a,a,B,A,B,a,a,B,B,A,A,b,b,a,b,b] 1 (by decide +kernel)).symm.trans (oe [a,b,a,B,B,a,a,b,b,A,A,B,A,A,B,A,b,A,B,B,a,B,B,A,b,A,B,A,A,B,A,A,b,b,a,a,B,B] [a,b,A,b,a,a,B,a,a,b,A,b,a,b,b,a,b,b,A,A,B,B,a,a,B,A,B,a,a,B,B,A,A,b,b,a,b,b] 1 true true 11 (by decide) (by decide +kernel))
    exact j.mp (right (e.mpr node1846_29) (i.mpr node1846_27))
  have node1846_31 : Law [a,b,a,B,B,a,a,b,b,A,A,B,B,a,a,B,A,B,a,a,B,B,A,A,b,b,a,a,B,B] := by
    have e := (fe [a,b,a,B,B,a,a,b,b,A,A,B,B,a,a,B,a,a,b,A,A,b,A,A,b,A,A,B,A,A,b,b,a,a,B,B] [B,a,a,B,B,A,A,b,b,a,a,B,B,a,b,a,B,B,a,a,b,b,A,A,B,B,a,a,B,A] 18 [a,a,B] 2 (by decide +kernel)).symm.trans (oe [a,b,a,B,B,a,a,b,b,A,A,B,B,a,a,B,A,B,a,a,B,B,A,A,b,b,a,a,B,B] [B,a,a,B,B,A,A,b,b,a,a,B,B,a,b,a,B,B,a,a,b,b,A,A,B,B,a,a,B,A] 1 false false 17 (by decide) (by decide +kernel))
    exact e.mp node1846_30
  exact node1846_31

#print axioms implies1846

theorem suffices1846 (h : holds Free.x Free.y "010110100110011010011010010101101001" "101001010110100110010101101001100110") : Finite Free.B :=
  free_row266.mpr (mark266.mpr (implies1846 (mark1846.mp h)))
#print axioms suffices1846
end Burnside5.Burnside.Shlepkin.PairLaw
