-- codex-2f29
import Burnside5.Core.FortyTwo
namespace Burnside5.Burnside.Last
open PC
set_option maxHeartbeats 42000000 in
set_option maxRecDepth 65536 in
theorem products46 :
    pcMul [] [3,4,3,4,4,4,4,3,4,4,4,4] =
    pcMul [] [4,4,4,4,3,4,4,4,4,3,4,3,29,34,34] := by decide +kernel
#print axioms products46
end Burnside5.Burnside.Last
