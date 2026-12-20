import Proof33
import Proof25
import Proof297
import Proof1846
import Back1846
import BackMore

/-! Twenty-four further rows of Shlepkin's Table 1, each equivalent in
the free Burnside group to finiteness. All indices are catalogue numbers.
The extra directions from representative to criterion use no native checks.
For the converse, four PC collection equalities are checked natively. -/
namespace Burnside5.Burnside.Shlepkin.PairLaw
open Letter
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem criterion33 : Finite Free.B ↔
    holds Free.x Free.y "01100110100110011001011001101001" "10011001011001101001011010010110" := by
  have E := mark33.trans mark33.symm
  exact ⟨fun h => E.mpr (back33 h), fun h => suffices33 (E.mp h)⟩

theorem mark34 : holds Free.x Free.y "01101001100101100110011010011001" "10010110100101101001100101100110" ↔
    Law [a,b,a,b,a,a,b,a,b,A,B,A,B,B,A,b,a,a,b,b,a,a,b,b,a,b,a,a,b,a,b,b] := by
  refine (paired [a,b,b,a,b,a,a,b,a,b,a,b,b,a,b,a,B,A,B,A,A,B,A,B,B,A,A,B,B,A,A,B] _ _ (by decide +kernel)).trans ?_
  refine (ce [a,b,b,a,b,a,a,b,a,b,a,b,b,a,b,a,B,A,B,A,A,B,A,B,B,A,A,B,B,A,A,B] [a,b,b,a,b,a,a,b,a,b,a,b,b,a,b,a,B,A,B,A,A,B,A,B,B,A,A,B,B,A,A,B] 0 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,a,a,b,a,b,A,B,A,B,B,A,B,A,A,B,B,A,A,B,B,A,b,a,a,b,a,b,b] [a,b,b,a,b,a,a,b,a,b,a,b,b,a,b,a,B,A,B,A,A,B,A,B,B,A,A,B,B,A,A,B] 1 true false 25 (by decide) (by decide +kernel)).trans ?_
  refine (fe [a,b,a,b,a,a,b,a,b,A,B,A,B,B,A,B,A,A,B,B,A,A,B,B,A,b,a,a,b,a,b,b] [b,a,a,b,b,a,a,b,b,a,b,a,a,b,a,b,b,a,b,a,b,a,a,b,a,b,A,B,A,B,B,A] 16 [b,b,a,a] 1 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,a,a,b,a,b,A,B,A,B,B,A,b,a,a,b,b,a,a,b,b,a,b,a,a,b,a,b,b] [b,a,a,b,b,a,a,b,b,a,b,a,a,b,a,b,b,a,b,a,b,a,a,b,a,b,A,B,A,B,B,A] 1 false false 15 (by decide) (by decide +kernel)).trans ?_
  exact Iff.rfl

theorem criterion34 : Finite Free.B ↔
    holds Free.x Free.y "01101001100101100110011010011001" "10010110100101101001100101100110" := by
  have E := mark34.trans mark33.symm
  exact ⟨fun h => E.mpr (back33 h), fun h => suffices33 (E.mp h)⟩

theorem mark44 : holds Free.x Free.y "01100110100110010110100101101001" "10011001011001100110100110010110" ↔
    Law [a,b,a,b,a,a,b,a,b,A,B,A,B,B,A,b,a,a,b,b,a,a,b,b,a,b,a,a,b,a,b,b] := by
  refine (paired [a,b,a,b,b,a,b,a,a,b,b,a,a,b,b,a,B,A,A,B,A,B,B,A,B,A,B,A,A,B,A,B] _ _ (by decide +kernel)).trans ?_
  refine (ce [a,b,a,b,b,a,b,a,a,b,b,a,a,b,b,a,B,A,A,B,A,B,B,A,B,A,B,A,A,B,A,B] [a,b,a,b,b,a,b,a,a,b,b,a,a,b,b,a,B,A,A,B,A,B,B,A,B,A,B,A,A,B,A,B] 0 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,a,a,b,a,b,A,B,A,B,B,A,B,A,A,B,B,A,A,B,B,A,b,a,a,b,a,b,b] [a,b,a,b,b,a,b,a,a,b,b,a,a,b,b,a,B,A,A,B,A,B,B,A,B,A,B,A,A,B,A,B] 4 false false 9 (by decide) (by decide +kernel)).trans ?_
  refine (fe [a,b,a,b,a,a,b,a,b,A,B,A,B,B,A,B,A,A,B,B,A,A,B,B,A,b,a,a,b,a,b,b] [b,a,a,b,b,a,a,b,b,a,b,a,a,b,a,b,b,a,b,a,b,a,a,b,a,b,A,B,A,B,B,A] 16 [b,b,a,a] 1 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,a,a,b,a,b,A,B,A,B,B,A,b,a,a,b,b,a,a,b,b,a,b,a,a,b,a,b,b] [b,a,a,b,b,a,a,b,b,a,b,a,a,b,a,b,b,a,b,a,b,a,a,b,a,b,A,B,A,B,B,A] 1 false false 15 (by decide) (by decide +kernel)).trans ?_
  exact Iff.rfl

theorem criterion44 : Finite Free.B ↔
    holds Free.x Free.y "01100110100110010110100101101001" "10011001011001100110100110010110" := by
  have E := mark44.trans mark33.symm
  exact ⟨fun h => E.mpr (back33 h), fun h => suffices33 (E.mp h)⟩

theorem mark45 : holds Free.x Free.y "01101001011010010110011010011001" "10010110011010011001100101100110" ↔
    Law [a,b,a,b,a,a,b,a,b,A,B,A,B,B,A,b,a,a,b,b,a,a,b,b,a,b,a,a,b,a,b,b] := by
  refine (paired [a,b,b,a,a,b,b,a,a,b,a,b,b,a,b,a,B,A,B,A,A,B,A,B,A,B,B,A,B,A,A,B] _ _ (by decide +kernel)).trans ?_
  refine (ce [a,b,b,a,a,b,b,a,a,b,a,b,b,a,b,a,B,A,B,A,A,B,A,B,A,B,B,A,B,A,A,B] [a,b,b,a,a,b,b,a,a,b,a,b,b,a,b,a,B,A,B,A,A,B,A,B,A,B,B,A,B,A,A,B] 0 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,a,a,b,a,b,A,B,A,B,B,A,B,A,A,B,B,A,A,B,B,A,b,a,a,b,a,b,b] [a,b,b,a,a,b,b,a,a,b,a,b,b,a,b,a,B,A,B,A,A,B,A,B,A,B,B,A,B,A,A,B] 1 false true 7 (by decide) (by decide +kernel)).trans ?_
  refine (fe [a,b,a,b,a,a,b,a,b,A,B,A,B,B,A,B,A,A,B,B,A,A,B,B,A,b,a,a,b,a,b,b] [b,a,a,b,b,a,a,b,b,a,b,a,a,b,a,b,b,a,b,a,b,a,a,b,a,b,A,B,A,B,B,A] 16 [b,b,a,a] 1 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,a,a,b,a,b,A,B,A,B,B,A,b,a,a,b,b,a,a,b,b,a,b,a,a,b,a,b,b] [b,a,a,b,b,a,a,b,b,a,b,a,a,b,a,b,b,a,b,a,b,a,a,b,a,b,A,B,A,B,B,A] 1 false false 15 (by decide) (by decide +kernel)).trans ?_
  exact Iff.rfl

theorem criterion45 : Finite Free.B ↔
    holds Free.x Free.y "01101001011010010110011010011001" "10010110011010011001100101100110" := by
  have E := mark45.trans mark33.symm
  exact ⟨fun h => E.mpr (back33 h), fun h => suffices33 (E.mp h)⟩

#print axioms criterion33

theorem criterion25 : Finite Free.B ↔
    holds Free.x Free.y "01011010010110011010011010011001" "10010101101010010101100110100110" := by
  have E := mark25.trans mark25.symm
  exact ⟨fun h => E.mpr (back25 h), fun h => suffices25 (E.mp h)⟩

theorem mark26 : holds Free.x Free.y "01100101100110101001010110101001" "10011001011001011001101001011010" ↔
    Law [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b,a,a,B,a,a,b,b] := by
  refine (paired [a,b,a,a,b,a,b,b,b,a,a,a,b,b,b,a,B,B,A,A,B,B,A,B,A,A,B,A,A,B,A,B] _ _ (by decide +kernel)).trans ?_
  refine (ce [a,b,a,a,b,a,b,b,b,a,a,a,b,b,b,a,B,B,A,A,B,B,A,B,A,A,B,A,A,B,A,B] [a,b,a,a,b,a,B,B,A,A,B,B,a,B,B,A,A,B,B,A,B,A,A,B,A,A,B,A,B] 0 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,B,B,A,A,b,A,A,b,A,A,B,B] [a,b,a,a,b,a,B,B,A,A,B,B,a,B,B,A,A,B,B,A,B,A,A,B,A,A,B,A,B] 2 true true 10 (by decide) (by decide +kernel)).trans ?_
  refine (fe [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,B,B,A,A,b,A,A,b,A,A,B,B] [a,a,B,a,a,b,b,a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b] 21 [B,a,a] 1 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b,a,a,B,a,a,b,b] [a,a,B,a,a,b,b,a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b] 1 false false 21 (by decide) (by decide +kernel)).trans ?_
  exact Iff.rfl

theorem criterion26 : Finite Free.B ↔
    holds Free.x Free.y "01100101100110101001010110101001" "10011001011001011001101001011010" := by
  have E := mark26.trans mark25.symm
  exact ⟨fun h => E.mpr (back25 h), fun h => suffices25 (E.mp h)⟩

theorem mark28 : holds Free.x Free.y "01100110100110100110010110100101" "10011010011001010110101001010110" ↔
    Law [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b,a,a,B,a,a,b,b] := by
  refine (paired [a,b,a,b,b,a,b,b,a,b,a,a,b,b,a,a,B,A,A,A,B,B,B,A,A,A,B,A,B,B,A,B] _ _ (by decide +kernel)).trans ?_
  refine (ce [a,b,a,b,b,a,b,b,a,b,a,a,b,b,a,a,B,A,A,A,B,B,B,A,A,A,B,A,B,B,A,B] [a,b,a,b,b,a,b,b,a,b,a,a,b,b,a,a,B,a,a,b,b,a,a,B,A,B,B,A,B] 0 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,B,B,A,A,b,A,A,b,A,A,B,B] [a,b,a,b,b,a,b,b,a,b,a,a,b,b,a,a,B,a,a,b,b,a,a,B,A,B,B,A,B] 2 false false 19 (by decide) (by decide +kernel)).trans ?_
  refine (fe [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,B,B,A,A,b,A,A,b,A,A,B,B] [a,a,B,a,a,b,b,a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b] 21 [B,a,a] 1 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b,a,a,B,a,a,b,b] [a,a,B,a,a,b,b,a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b] 1 false false 21 (by decide) (by decide +kernel)).trans ?_
  exact Iff.rfl

theorem criterion28 : Finite Free.B ↔
    holds Free.x Free.y "01100110100110100110010110100101" "10011010011001010110101001010110" := by
  have E := mark28.trans mark25.symm
  exact ⟨fun h => E.mpr (back25 h), fun h => suffices25 (E.mp h)⟩

theorem mark30 : holds Free.x Free.y "01101010010101101010011001011001" "10100101101001100101100101100110" ↔
    Law [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b,a,a,B,a,a,b,b] := by
  refine (paired [a,b,b,b,a,a,a,b,b,b,a,b,a,a,b,a,B,A,B,A,A,B,A,A,B,A,B,B,A,A,B,B] _ _ (by decide +kernel)).trans ?_
  refine (ce [a,b,b,b,a,a,a,b,b,b,a,b,a,a,b,a,B,A,B,A,A,B,A,A,B,A,B,B,A,A,B,B] [a,B,B,A,A,B,B,a,b,a,a,b,a,B,A,B,A,A,B,A,A,B,A,B,B,A,A,B,B] 0 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,B,B,A,A,b,A,A,b,A,A,B,B] [a,B,B,A,A,B,B,a,b,a,a,b,a,B,A,B,A,A,B,A,A,B,A,B,B,A,A,B,B] 3 true false 6 (by decide) (by decide +kernel)).trans ?_
  refine (fe [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,B,B,A,A,b,A,A,b,A,A,B,B] [a,a,B,a,a,b,b,a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b] 21 [B,a,a] 1 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b,a,a,B,a,a,b,b] [a,a,B,a,a,b,b,a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b] 1 false false 21 (by decide) (by decide +kernel)).trans ?_
  exact Iff.rfl

theorem criterion30 : Finite Free.B ↔
    holds Free.x Free.y "01101010010101101010011001011001" "10100101101001100101100101100110" := by
  have E := mark30.trans mark25.symm
  exact ⟨fun h => E.mpr (back25 h), fun h => suffices25 (E.mp h)⟩

theorem mark36 : holds Free.x Free.y "01011010011001101001100110100101" "10010101101010010110101001010110" ↔
    Law [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b,a,a,B,a,a,b,b] := by
  refine (paired [a,a,b,b,a,b,a,b,b,a,b,a,b,b,a,a,B,A,A,A,B,B,B,A,A,B,B,B,A,A,A,B] _ _ (by decide +kernel)).trans ?_
  refine (ce [a,a,b,b,a,b,a,b,b,a,b,a,b,b,a,a,B,A,A,A,B,B,B,A,A,B,B,B,A,A,A,B] [a,a,b,b,a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b,a,a,B] 0 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b,a,a,B,a,a,b,b] [a,a,b,b,a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b,a,a,B] 1 false false 24 (by decide) (by decide +kernel)).trans ?_
  exact Iff.rfl

theorem criterion36 : Finite Free.B ↔
    holds Free.x Free.y "01011010011001101001100110100101" "10010101101010010110101001010110" := by
  have E := mark36.trans mark25.symm
  exact ⟨fun h => E.mpr (back25 h), fun h => suffices25 (E.mp h)⟩

theorem mark42 : holds Free.x Free.y "01100101101010010110101001011001" "10100101100110010110011001011010" ↔
    Law [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b,a,a,B,a,a,b,b] := by
  refine (paired [a,b,a,a,b,b,b,a,a,b,b,b,a,a,b,a,B,B,A,A,B,A,B,A,A,B,A,B,A,A,B,B] _ _ (by decide +kernel)).trans ?_
  refine (ce [a,b,a,a,b,b,b,a,a,b,b,b,a,a,b,a,B,B,A,A,B,A,B,A,A,B,A,B,A,A,B,B] [a,b,a,a,B,B,a,a,B,B,a,a,b,a,B,B,A,A,B,A,B,A,A,B,A,B,A,A,B,B] 0 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,b,a,b,a,b,b,a,a,B,A,B,B,a,a,B,B,a,a,B,B,A,B,a,a,b,b] [a,b,a,a,B,B,a,a,B,B,a,a,b,a,B,B,A,A,B,A,B,A,A,B,A,B,A,A,B,B] 1 true true 4 (by decide) (by decide +kernel)).trans ?_
  refine (fe [a,b,a,b,b,a,b,a,b,b,a,a,B,A,B,B,a,a,B,B,a,a,B,B,A,B,a,a,b,b] [b,b,A,A,b,b,a,a,B,a,a,b,b,a,b,a,b,b,a,b,a,b,b,a,a,B,a,a] 14 [A,A,b,b] 2 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b,a,a,B,a,a,b,b] [b,b,A,A,b,b,a,a,B,a,a,b,b,a,b,a,b,b,a,b,a,b,b,a,a,B,a,a] 1 false false 15 (by decide) (by decide +kernel)).trans ?_
  exact Iff.rfl

theorem criterion42 : Finite Free.B ↔
    holds Free.x Free.y "01100101101010010110101001011001" "10100101100110010110011001011010" := by
  have E := mark42.trans mark25.symm
  exact ⟨fun h => E.mpr (back25 h), fun h => suffices25 (E.mp h)⟩

theorem mark1757 : holds Free.x Free.y "011001011001101001011010010101011010" "100110011001011001011001101010010101" ↔
    Law [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b,a,a,B,a,a,b,b] := by
  refine (paired [a,b,a,a,b,a,b,b,a,a,b,b,a,a,a,a,b,b,A,A,A,B,B,B,A,B,A,A,B,A,A,B,A,B,A,B] _ _ (by decide +kernel)).trans ?_
  refine (ce [a,b,a,a,b,a,b,b,a,a,b,b,a,a,a,a,b,b,A,A,A,B,B,B,A,B,A,A,B,A,A,B,A,B,A,B] [a,b,a,a,b,a,b,b,a,a,b,b,A,b,b,a,a,b,b,A,B,A,A,B,A,A,B,A,B,A,B] 0 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,a,b,b,a,b,b,a,b,A,A,B,B,A,A,b,A,A,B,B,A,A,B,A,B,B,A,B] [a,b,a,a,b,a,b,b,a,a,b,b,A,b,b,a,a,b,b,A,B,A,A,B,A,A,B,A,B,A,B] 1 true true 0 (by decide) (by decide +kernel)).trans ?_
  refine (fe [a,b,a,b,a,b,b,a,b,b,a,b,A,A,B,B,A,A,b,A,A,B,B,A,A,B,A,B,B,A,B] [A,B,A,b,a,b,b,a,b,A,A,B,B,A,A,b,A,A,B,B,A,A,B,A,B,B,A,B,B] 0 [B,A] 1 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,B,B,A,A,b,A,A,b,A,A,B,B] [A,B,A,b,a,b,b,a,b,A,A,B,B,A,A,b,A,A,B,B,A,A,B,A,B,B,A,B,B] 2 false true 7 (by decide) (by decide +kernel)).trans ?_
  refine (fe [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,B,B,A,A,b,A,A,b,A,A,B,B] [a,a,B,a,a,b,b,a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b] 21 [B,a,a] 1 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b,a,a,B,a,a,b,b] [a,a,B,a,a,b,b,a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b] 1 false false 21 (by decide) (by decide +kernel)).trans ?_
  exact Iff.rfl

theorem criterion1757 : Finite Free.B ↔
    holds Free.x Free.y "011001011001101001011010010101011010" "100110011001011001011001101010010101" := by
  have E := mark1757.trans mark25.symm
  exact ⟨fun h => E.mpr (back25 h), fun h => suffices25 (E.mp h)⟩

theorem mark1781 : holds Free.x Free.y "010101101010011001011001011001100110" "101001010101101001011010011001011001" ↔
    Law [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b,a,a,B,a,a,b,b] := by
  refine (paired [a,a,a,b,b,b,a,b,a,a,b,a,a,b,a,b,a,b,A,B,A,A,B,A,B,B,A,A,B,B,A,A,A,A,B,B] _ _ (by decide +kernel)).trans ?_
  refine (ce [a,a,a,b,b,b,a,b,a,a,b,a,a,b,a,b,a,b,A,B,A,A,B,A,B,B,A,A,B,B,A,A,A,A,B,B] [A,A,B,B,a,b,a,a,b,a,a,b,a,b,a,b,A,B,A,A,B,A,B,B,A,A,B,B,a,B,B] 0 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,a,b,b,a,b,b,a,b,A,A,B,B,A,A,b,A,A,B,B,A,A,B,A,B,B,A,B] [A,A,B,B,a,b,a,a,b,a,a,b,a,b,a,b,A,B,A,A,B,A,B,B,A,A,B,B,a,B,B] 4 true true 15 (by decide) (by decide +kernel)).trans ?_
  refine (fe [a,b,a,b,a,b,b,a,b,b,a,b,A,A,B,B,A,A,b,A,A,B,B,A,A,B,A,B,B,A,B] [A,B,A,b,a,b,b,a,b,A,A,B,B,A,A,b,A,A,B,B,A,A,B,A,B,B,A,B,B] 0 [B,A] 1 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,B,B,A,A,b,A,A,b,A,A,B,B] [A,B,A,b,a,b,b,a,b,A,A,B,B,A,A,b,A,A,B,B,A,A,B,A,B,B,A,B,B] 2 false true 7 (by decide) (by decide +kernel)).trans ?_
  refine (fe [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,B,B,A,A,b,A,A,b,A,A,B,B] [a,a,B,a,a,b,b,a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b] 21 [B,a,a] 1 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b,a,a,B,a,a,b,b] [a,a,B,a,a,b,b,a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b] 1 false false 21 (by decide) (by decide +kernel)).trans ?_
  exact Iff.rfl

theorem criterion1781 : Finite Free.B ↔
    holds Free.x Free.y "010101101010011001011001011001100110" "101001010101101001011010011001011001" := by
  have E := mark1781.trans mark25.symm
  exact ⟨fun h => E.mpr (back25 h), fun h => suffices25 (E.mp h)⟩

theorem mark1805 : holds Free.x Free.y "010101101001010110101001101010010101" "101001010101101001011001100101100110" ↔
    Law [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b,a,a,B,a,a,b,b] := by
  refine (paired [a,a,a,b,b,a,a,a,b,b,b,a,b,b,b,a,a,a,B,A,B,A,A,B,A,B,A,A,B,B,A,A,A,A,B,B] _ _ (by decide +kernel)).trans ?_
  refine (ce [a,a,a,b,b,a,a,a,b,b,b,a,b,b,b,a,a,a,B,A,B,A,A,B,A,B,A,A,B,B,A,A,A,A,B,B] [A,A,b,b,A,A,B,B,a,B,B,A,A,B,A,B,A,A,B,A,B,A,A,B,B,a,B,B] 0 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b,a,a,B,a,a,b,b] [A,A,b,b,A,A,B,B,a,B,B,A,A,B,A,B,A,A,B,A,B,A,A,B,B,a,B,B] 1 true true 7 (by decide) (by decide +kernel)).trans ?_
  exact Iff.rfl

theorem criterion1805 : Finite Free.B ↔
    holds Free.x Free.y "010101101001010110101001101010010101" "101001010101101001011001100101100110" := by
  have E := mark1805.trans mark25.symm
  exact ⟨fun h => E.mpr (back25 h), fun h => suffices25 (E.mp h)⟩

theorem mark1806 : holds Free.x Free.y "010101101010011010100101011010010101" "100110010110011001011010010101011010" ↔
    Law [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b,a,a,B,a,a,b,b] := by
  refine (paired [a,a,a,b,b,b,a,b,b,b,a,a,a,b,b,a,a,a,B,B,A,A,A,A,B,B,A,A,B,A,B,A,A,B,A,B] _ _ (by decide +kernel)).trans ?_
  refine (ce [a,a,a,b,b,b,a,b,b,b,a,a,a,b,b,a,a,a,B,B,A,A,A,A,B,B,A,A,B,A,B,A,A,B,A,B] [A,A,B,B,a,B,B,A,A,b,b,A,A,B,B,a,B,B,A,A,B,A,B,A,A,B,A,B] 0 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b,a,a,B,a,a,b,b] [A,A,B,B,a,B,B,A,A,b,b,A,A,B,B,a,B,B,A,A,B,A,B,A,A,B,A,B] 1 true true 0 (by decide) (by decide +kernel)).trans ?_
  exact Iff.rfl

theorem criterion1806 : Finite Free.B ↔
    holds Free.x Free.y "010101101010011010100101011010010101" "100110010110011001011010010101011010" := by
  have E := mark1806.trans mark25.symm
  exact ⟨fun h => E.mpr (back25 h), fun h => suffices25 (E.mp h)⟩

theorem mark1981 : holds Free.x Free.y "010110100101101001011010100110100110" "101001011010010110011010011010011001" ↔
    Law [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b,a,a,B,a,a,b,b] := by
  refine (paired [a,a,b,b,a,a,b,b,a,a,b,b,b,a,b,b,a,b,A,B,A,B,B,A,B,B,A,B,A,A,B,B,A,A,B,B] _ _ (by decide +kernel)).trans ?_
  refine (ce [a,a,b,b,a,a,b,b,a,a,b,b,b,a,b,b,a,b,A,B,A,B,B,A,B,B,A,B,A,A,B,B,A,A,B,B] [a,a,b,b,a,a,b,b,a,a,B,B,a,b,b,a,b,A,B,A,B,B,A,B,B,A,B,A,A,B,B,A,A,B,B] 0 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,a,B,A,A,b,A,A,B,B,a,a,b,b,a,a,B,a,a,B,a,a,b,b,A,B,A,B] [a,a,b,b,a,a,b,b,a,a,B,B,a,b,b,a,b,A,B,A,B,B,A,B,B,A,B,A,A,B,B,A,A,B,B] 2 false false 0 (by decide) (by decide +kernel)).trans ?_
  refine (fe [a,b,a,b,a,B,A,A,b,A,A,B,B,a,a,b,b,a,a,B,a,a,B,a,a,b,b,A,B,A,B] [A,B,A,B,B,A,A,b,A,A,B,B,a,a,b,b,a,a,B,a,a,B,a,a,b,b,A,B,A,B,B] 0 [B,A] 1 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,B,B,A,A,b,A,A,b,A,A,B,B] [A,B,A,B,B,A,A,b,A,A,B,B,a,a,b,b,a,a,B,a,a,B,a,a,b,b,A,B,A,B,B] 4 false false 5 (by decide) (by decide +kernel)).trans ?_
  refine (fe [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,B,B,A,A,b,A,A,b,A,A,B,B] [a,a,B,a,a,b,b,a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b] 21 [B,a,a] 1 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b,a,a,B,a,a,b,b] [a,a,B,a,a,b,b,a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b] 1 false false 21 (by decide) (by decide +kernel)).trans ?_
  exact Iff.rfl

theorem criterion1981 : Finite Free.B ↔
    holds Free.x Free.y "010110100101101001011010100110100110" "101001011010010110011010011010011001" := by
  have E := mark1981.trans mark25.symm
  exact ⟨fun h => E.mpr (back25 h), fun h => suffices25 (E.mp h)⟩

theorem mark2027 : holds Free.x Free.y "010101011001100101100101100110100101" "100101100110101001010110101001101010" ↔
    Law [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b,a,a,B,a,a,b,b] := by
  refine (paired [a,a,a,a,b,a,b,a,a,b,a,a,b,a,b,b,a,a,B,B,B,A,B,B,B,A,A,A,B,B,B,A,B,A,A,B] _ _ (by decide +kernel)).trans ?_
  refine (ce [a,a,a,a,b,a,b,a,a,b,a,a,b,a,b,b,a,a,B,B,B,A,B,B,B,A,A,A,B,B,B,A,B,A,A,B] [A,b,a,b,a,a,b,a,a,b,a,b,b,a,a,b,b,A,b,b,a,a,b,b,A,B,A,A,B] 0 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,B,B,A,A,b,A,A,b,A,A,B,B] [A,b,a,b,a,a,b,a,a,b,a,b,b,a,a,b,b,A,b,b,a,a,b,b,A,B,A,A,B] 2 true false 18 (by decide) (by decide +kernel)).trans ?_
  refine (fe [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,B,B,A,A,b,A,A,b,A,A,B,B] [a,a,B,a,a,b,b,a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b] 21 [B,a,a] 1 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b,a,a,B,a,a,b,b] [a,a,B,a,a,b,b,a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b] 1 false false 21 (by decide) (by decide +kernel)).trans ?_
  exact Iff.rfl

theorem criterion2027 : Finite Free.B ↔
    holds Free.x Free.y "010101011001100101100101100110100101" "100101100110101001010110101001101010" := by
  have E := mark2027.trans mark25.symm
  exact ⟨fun h => E.mpr (back25 h), fun h => suffices25 (E.mp h)⟩

theorem mark2035 : holds Free.x Free.y "010101011010010110011001011001100101" "100101101010010110101001011001101010" ↔
    Law [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b,a,a,B,a,a,b,b] := by
  refine (paired [a,a,a,a,b,b,a,a,b,a,b,a,a,b,a,b,a,a,B,B,B,A,B,A,A,B,B,B,A,A,B,B,B,A,A,B] _ _ (by decide +kernel)).trans ?_
  refine (ce [a,a,a,a,b,b,a,a,b,a,b,a,a,b,a,b,a,a,B,B,B,A,B,A,A,B,B,B,A,A,B,B,B,A,A,B] [A,b,b,a,a,b,a,b,a,a,b,a,b,a,a,b,b,A,B,A,A,b,b,A,A,b,b,A,A,B] 0 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,b,a,b,a,b,b,a,a,B,A,B,B,a,a,B,B,a,a,B,B,A,B,a,a,b,b] [A,b,b,a,a,b,a,b,a,a,b,a,b,a,a,b,b,A,B,A,A,b,b,A,A,b,b,A,A,B] 1 true false 25 (by decide) (by decide +kernel)).trans ?_
  refine (fe [a,b,a,b,b,a,b,a,b,b,a,a,B,A,B,B,a,a,B,B,a,a,B,B,A,B,a,a,b,b] [b,b,A,A,b,b,a,a,B,a,a,b,b,a,b,a,b,b,a,b,a,b,b,a,a,B,a,a] 14 [A,A,b,b] 2 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,b,a,b,a,b,b,a,a,B,a,a,b,b,A,A,b,b,a,a,B,a,a,b,b] [b,b,A,A,b,b,a,a,B,a,a,b,b,a,b,a,b,b,a,b,a,b,b,a,a,B,a,a] 1 false false 15 (by decide) (by decide +kernel)).trans ?_
  exact Iff.rfl

theorem criterion2035 : Finite Free.B ↔
    holds Free.x Free.y "010101011010010110011001011001100101" "100101101010010110101001011001101010" := by
  have E := mark2035.trans mark25.symm
  exact ⟨fun h => E.mpr (back25 h), fun h => suffices25 (E.mp h)⟩

#print axioms criterion25

theorem criterion297 : Finite Free.B ↔
    holds Free.x Free.y "0110100101011010011010010101101001" "1001010110100110011001101001010110" := by
  have E := mark297.trans mark297.symm
  exact ⟨fun h => E.mpr (back297 h), fun h => suffices297 (E.mp h)⟩

theorem mark1845 : holds Free.x Free.y "010101011001010110010101011001010110" "100110100101011010100101011010011001" ↔
    Law [a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,a,B,a,a,B,a,B,a,a,B] := by
  refine (paired [a,a,a,a,b,a,a,a,b,a,a,a,a,b,a,a,a,b,A,B,A,B,B,A,A,A,B,B,B,A,A,A,B,B,A,B] _ _ (by decide +kernel)).trans ?_
  refine (ce [a,a,a,a,b,a,a,a,b,a,a,a,a,b,a,a,a,b,A,B,A,B,B,A,A,A,B,B,B,A,A,A,B,B,A,B] [A,b,A,A,b,A,b,A,A,b,A,B,A,B,B,a,a,b,b,a,a,B,B,A,B] 0 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,a,B,a,a,B,a,B,a,a,B] [A,b,A,A,b,A,b,A,A,b,A,B,A,B,B,a,a,b,b,a,a,B,B,A,B] 1 false true 24 (by decide) (by decide +kernel)).trans ?_
  exact Iff.rfl

theorem criterion1845 : Finite Free.B ↔
    holds Free.x Free.y "010101011001010110010101011001010110" "100110100101011010100101011010011001" := by
  have E := mark1845.trans mark297.symm
  exact ⟨fun h => E.mpr (back297 h), fun h => suffices297 (E.mp h)⟩

theorem mark1906 : holds Free.x Free.y "011001101001010110101001010110100110" "100101011001010101100101011001010101" ↔
    Law [a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,a,B,a,a,B,a,B,a,a,B] := by
  refine (paired [a,b,a,b,b,a,a,a,b,b,b,a,a,a,b,b,a,b,A,A,A,A,B,A,A,A,B,A,A,A,A,B,A,A,A,B] _ _ (by decide +kernel)).trans ?_
  refine (ce [a,b,a,b,b,a,a,a,b,b,b,a,a,a,b,b,a,b,A,A,A,A,B,A,A,A,B,A,A,A,A,B,A,A,A,B] [a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,a,B,a,a,B,a,B,a,a,B] 0 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,a,B,a,a,B,a,B,a,a,B] [a,b,a,b,b,A,A,B,B,A,A,b,b,a,b,a,B,a,a,B,a,B,a,a,B] 1 false false 0 (by decide) (by decide +kernel)).trans ?_
  exact Iff.rfl

theorem criterion1906 : Finite Free.B ↔
    holds Free.x Free.y "011001101001010110101001010110100110" "100101011001010101100101011001010101" := by
  have E := mark1906.trans mark297.symm
  exact ⟨fun h => E.mpr (back297 h), fun h => suffices297 (E.mp h)⟩

#print axioms criterion297

theorem criterion1846 : Finite Free.B ↔
    holds Free.x Free.y "010110100110011010011010010101101001" "101001010110100110010101101001100110" := by
  have E := mark1846.trans mark1846.symm
  exact ⟨fun h => E.mpr (back1846 h), fun h => suffices1846 (E.mp h)⟩

theorem mark1850 : holds Free.x Free.y "011001100101101010011001011010100101" "100101101010010110010110011001011010" ↔
    Law [a,b,a,b,a,a,b,b,a,a,B,B,A,B,B,A,B,a,b,b,a,a,B,B,a,a,B,B,A,B,a,a,B] := by
  refine (paired [a,b,a,b,a,a,b,b,b,a,b,a,a,b,b,b,a,a,B,B,A,A,B,A,B,A,A,B,A,A,B,B,B,A,A,B] _ _ (by decide +kernel)).trans ?_
  refine (ce [a,b,a,b,a,a,b,b,b,a,b,a,a,b,b,b,a,a,B,B,A,A,B,A,B,A,A,B,A,A,B,B,B,A,A,B] [a,b,a,b,a,a,B,B,a,b,a,a,B,B,a,a,B,B,A,A,B,A,B,A,A,B,A,A,b,b,A,A,B] 0 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,a,a,B,B,a,b,a,a,B,B,a,a,B,B,A,A,B,A,B,A,A,B,A,A,b,b,A,A,B] [a,b,a,b,a,a,B,B,a,b,a,a,B,B,a,a,B,B,A,A,B,A,B,A,A,B,A,A,b,b,A,A,B] 1 false false 0 (by decide) (by decide +kernel)).trans ?_
  refine (fe [a,b,a,b,a,a,B,B,a,b,a,a,B,B,a,a,B,B,A,A,B,A,B,A,A,B,A,A,b,b,A,A,B] [A,B,A,B,a,B,B,a,b,a,a,B,B,a,a,B,B,A,A,B,A,B,A,A,B,A,A,b,b,A,A,B,B] 0 [B,A] 1 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,a,a,b,b,A,A,b,b,a,b,b,a,b,a,b,b,a,a,B,B,a,a,B,B,A,B,a,a,B] [A,B,A,B,a,B,B,a,b,a,a,B,B,a,a,B,B,A,A,B,A,B,A,A,B,A,A,b,b,A,A,B,B] 1 true true 29 (by decide) (by decide +kernel)).trans ?_
  refine (fe [a,b,a,b,a,a,b,b,A,A,b,b,a,b,b,a,b,a,b,b,a,a,B,B,a,a,B,B,A,B,a,a,B] [B,B,A,B,B,A,B,a,b,b,a,a,B,B,a,a,B,B,A,B,a,a,B,a,b,a,b,a,a,b,b,a,a] 10 [A,B,B] 1 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,a,a,b,b,a,a,B,B,A,B,B,A,B,a,b,b,a,a,B,B,a,a,B,B,A,B,a,a,B] [B,B,A,B,B,A,B,a,b,b,a,a,B,B,a,a,B,B,A,B,a,a,B,a,b,a,b,a,a,b,b,a,a] 1 false false 10 (by decide) (by decide +kernel)).trans ?_
  exact Iff.rfl

theorem criterion1850 : Finite Free.B ↔
    holds Free.x Free.y "011001100101101010011001011010100101" "100101101010010110010110011001011010" := by
  have E := mark1850.trans mark1846.symm
  exact ⟨fun h => E.mpr (back1846 h), fun h => suffices1846 (E.mp h)⟩

theorem mark1891 : holds Free.x Free.y "010110101001011001101010010110011001" "101001011001100101100101101010010110" ↔
    Law [a,b,a,b,a,a,b,b,a,a,B,B,A,B,B,A,B,a,b,b,a,a,B,B,a,a,B,B,A,B,a,a,B] := by
  refine (paired [a,a,b,b,b,a,a,b,a,b,b,b,a,a,b,a,b,a,B,A,A,B,B,B,A,A,B,A,A,B,A,B,A,A,B,B] _ _ (by decide +kernel)).trans ?_
  refine (ce [a,a,b,b,b,a,a,b,a,b,b,b,a,a,b,a,b,a,B,A,A,B,B,B,A,A,B,A,A,B,A,B,A,A,B,B] [a,a,B,B,a,a,b,a,B,B,a,a,b,a,b,a,B,A,A,b,b,A,A,B,A,A,B,A,B,A,A,B,B] 0 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,a,a,B,B,a,b,a,a,B,B,a,a,B,B,A,A,B,A,B,A,A,B,A,A,b,b,A,A,B] [a,a,B,B,a,a,b,a,B,B,a,a,b,a,b,a,B,A,A,b,b,A,A,B,A,A,B,A,B,A,A,B,B] 4 false true 17 (by decide) (by decide +kernel)).trans ?_
  refine (fe [a,b,a,b,a,a,B,B,a,b,a,a,B,B,a,a,B,B,A,A,B,A,B,A,A,B,A,A,b,b,A,A,B] [A,B,A,B,a,B,B,a,b,a,a,B,B,a,a,B,B,A,A,B,A,B,A,A,B,A,A,b,b,A,A,B,B] 0 [B,A] 1 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,a,a,b,b,A,A,b,b,a,b,b,a,b,a,b,b,a,a,B,B,a,a,B,B,A,B,a,a,B] [A,B,A,B,a,B,B,a,b,a,a,B,B,a,a,B,B,A,A,B,A,B,A,A,B,A,A,b,b,A,A,B,B] 1 true true 29 (by decide) (by decide +kernel)).trans ?_
  refine (fe [a,b,a,b,a,a,b,b,A,A,b,b,a,b,b,a,b,a,b,b,a,a,B,B,a,a,B,B,A,B,a,a,B] [B,B,A,B,B,A,B,a,b,b,a,a,B,B,a,a,B,B,A,B,a,a,B,a,b,a,b,a,a,b,b,a,a] 10 [A,B,B] 1 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,a,a,b,b,a,a,B,B,A,B,B,A,B,a,b,b,a,a,B,B,a,a,B,B,A,B,a,a,B] [B,B,A,B,B,A,B,a,b,b,a,a,B,B,a,a,B,B,A,B,a,a,B,a,b,a,b,a,a,b,b,a,a] 1 false false 10 (by decide) (by decide +kernel)).trans ?_
  exact Iff.rfl

theorem criterion1891 : Finite Free.B ↔
    holds Free.x Free.y "010110101001011001101010010110011001" "101001011001100101100101101010010110" := by
  have E := mark1891.trans mark1846.symm
  exact ⟨fun h => E.mpr (back1846 h), fun h => suffices1846 (E.mp h)⟩

theorem mark1907 : holds Free.x Free.y "011010010101101001101001100110100101" "100110011010010101100110100101011010" ↔
    Law [a,b,a,b,a,a,b,b,a,a,B,B,A,B,B,A,B,a,b,b,a,a,B,B,a,a,B,B,A,B,a,a,B] := by
  refine (paired [a,b,b,a,a,a,b,b,a,b,b,a,b,a,b,b,a,a,B,B,A,A,A,B,B,A,B,A,A,A,B,B,A,B,A,B] _ _ (by decide +kernel)).trans ?_
  refine (ce [a,b,b,a,a,a,b,b,a,b,b,a,b,a,b,b,a,a,B,B,A,A,A,B,B,A,B,A,A,A,B,B,A,B,A,B] [a,b,b,A,A,b,b,a,b,b,a,b,a,b,b,a,a,B,B,a,a,B,B,A,B,a,a,B,B,A,B,A,B] 0 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,a,a,B,B,a,b,a,a,B,B,a,a,B,B,A,A,B,A,B,A,A,B,A,A,b,b,A,A,B] [a,b,b,A,A,b,b,a,b,b,a,b,a,b,b,a,a,B,B,a,a,B,B,A,B,a,a,B,B,A,B,A,B] 1 true true 0 (by decide) (by decide +kernel)).trans ?_
  refine (fe [a,b,a,b,a,a,B,B,a,b,a,a,B,B,a,a,B,B,A,A,B,A,B,A,A,B,A,A,b,b,A,A,B] [A,B,A,B,a,B,B,a,b,a,a,B,B,a,a,B,B,A,A,B,A,B,A,A,B,A,A,b,b,A,A,B,B] 0 [B,A] 1 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,a,a,b,b,A,A,b,b,a,b,b,a,b,a,b,b,a,a,B,B,a,a,B,B,A,B,a,a,B] [A,B,A,B,a,B,B,a,b,a,a,B,B,a,a,B,B,A,A,B,A,B,A,A,B,A,A,b,b,A,A,B,B] 1 true true 29 (by decide) (by decide +kernel)).trans ?_
  refine (fe [a,b,a,b,a,a,b,b,A,A,b,b,a,b,b,a,b,a,b,b,a,a,B,B,a,a,B,B,A,B,a,a,B] [B,B,A,B,B,A,B,a,b,b,a,a,B,B,a,a,B,B,A,B,a,a,B,a,b,a,b,a,a,b,b,a,a] 10 [A,B,B] 1 (by decide +kernel)).symm.trans ?_
  refine (oe [a,b,a,b,a,a,b,b,a,a,B,B,A,B,B,A,B,a,b,b,a,a,B,B,a,a,B,B,A,B,a,a,B] [B,B,A,B,B,A,B,a,b,b,a,a,B,B,a,a,B,B,A,B,a,a,B,a,b,a,b,a,a,b,b,a,a] 1 false false 10 (by decide) (by decide +kernel)).trans ?_
  exact Iff.rfl

theorem criterion1907 : Finite Free.B ↔
    holds Free.x Free.y "011010010101101001101001100110100101" "100110011010010101100110100101011010" := by
  have E := mark1907.trans mark1846.symm
  exact ⟨fun h => E.mpr (back1846 h), fun h => suffices1846 (E.mp h)⟩

#print axioms criterion1846

def NewRows : Prop :=
  holds Free.x Free.y "01100110100110011001011001101001" "10011001011001101001011010010110" ∨
  holds Free.x Free.y "01101001100101100110011010011001" "10010110100101101001100101100110" ∨
  holds Free.x Free.y "01100110100110010110100101101001" "10011001011001100110100110010110" ∨
  holds Free.x Free.y "01101001011010010110011010011001" "10010110011010011001100101100110" ∨
  holds Free.x Free.y "01011010010110011010011010011001" "10010101101010010101100110100110" ∨
  holds Free.x Free.y "01100101100110101001010110101001" "10011001011001011001101001011010" ∨
  holds Free.x Free.y "01100110100110100110010110100101" "10011010011001010110101001010110" ∨
  holds Free.x Free.y "01101010010101101010011001011001" "10100101101001100101100101100110" ∨
  holds Free.x Free.y "01011010011001101001100110100101" "10010101101010010110101001010110" ∨
  holds Free.x Free.y "01100101101010010110101001011001" "10100101100110010110011001011010" ∨
  holds Free.x Free.y "011001011001101001011010010101011010" "100110011001011001011001101010010101" ∨
  holds Free.x Free.y "010101101010011001011001011001100110" "101001010101101001011010011001011001" ∨
  holds Free.x Free.y "010101101001010110101001101010010101" "101001010101101001011001100101100110" ∨
  holds Free.x Free.y "010101101010011010100101011010010101" "100110010110011001011010010101011010" ∨
  holds Free.x Free.y "010110100101101001011010100110100110" "101001011010010110011010011010011001" ∨
  holds Free.x Free.y "010101011001100101100101100110100101" "100101100110101001010110101001101010" ∨
  holds Free.x Free.y "010101011010010110011001011001100101" "100101101010010110101001011001101010" ∨
  holds Free.x Free.y "0110100101011010011010010101101001" "1001010110100110011001101001010110" ∨
  holds Free.x Free.y "010101011001010110010101011001010110" "100110100101011010100101011010011001" ∨
  holds Free.x Free.y "011001101001010110101001010110100110" "100101011001010101100101011001010101" ∨
  holds Free.x Free.y "010110100110011010011010010101101001" "101001010110100110010101101001100110" ∨
  holds Free.x Free.y "011001100101101010011001011010100101" "100101101010010110010110011001011010" ∨
  holds Free.x Free.y "010110101001011001101010010110011001" "101001011001100101100101101010010110" ∨
  holds Free.x Free.y "011010010101101001101001100110100101" "100110011010010101100110100101011010"

theorem any_new : NewRows ↔ Finite Free.B := by
  simp only [NewRows,
    ← criterion33,
    ← criterion34,
    ← criterion44,
    ← criterion45,
    ← criterion25,
    ← criterion26,
    ← criterion28,
    ← criterion30,
    ← criterion36,
    ← criterion42,
    ← criterion1757,
    ← criterion1781,
    ← criterion1805,
    ← criterion1806,
    ← criterion1981,
    ← criterion2027,
    ← criterion2035,
    ← criterion297,
    ← criterion1845,
    ← criterion1906,
    ← criterion1846,
    ← criterion1850,
    ← criterion1891,
    ← criterion1907, or_self]

theorem excluded (h : Infinite Free.B) : ¬NewRows := by
  rw [any_new]
  exact h.not_finite

#print axioms excluded
end Burnside5.Burnside.Shlepkin.PairLaw
