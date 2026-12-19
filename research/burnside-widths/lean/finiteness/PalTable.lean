-- PalTable.lean
import Burnside.Short
open Burnside
namespace PalindromeStep
def v0 : PC.W := [4,4,9,9,11,11,11,11,12,13,13,13,15,15,16,16,17,17,18,18,19,19,19,22,23,23,24,24,24,24,25,26,26,26,29,29,31,32,32,33,33,33,34,34,34,34]
def v1 : PC.W := [6,6,11,11,15,16,16,16,19,19,19,19,20,20,21,21,23,24,24,24,24,25,25,25,25,27,29,29,29,29,30,30,32,33,33,34]
def v2 : PC.W := [11,16,23,23,23,24,24,24,24,25,26,26,26,26,30,30,30,30,31,31,33,33,33,33,34,34]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
theorem table :
    PC.entry 2 1 = [3] ∧ PC.entry 3 1 = [4] ∧
    PC.pcMul [] [3,3,4,3,3,4,3] = v0 ∧
    PC.pcMul v0 [1] = 1 :: PC.pcMul v0 v1 ∧
    PC.pcMul v1 [1] = 1 :: PC.pcMul v1 v2 ∧
    PC.pcMul v2 [1] = 1 :: v2 := by decide +kernel

#print axioms table
end PalindromeStep
