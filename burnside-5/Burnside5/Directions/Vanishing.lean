-- Burnside5/Directions/Vanishing.lean
import Burnside5.Directions.Witness

namespace Burnside.Witness
open Sweep

def lines (a : Fin 3) : Planes :=
  if a = 0 then [(0,1),(1,4),(1,1),(1,0)]
  else if a = 1 then [(0,1),(1,4),(1,1),(1,2)]
  else [(1,4),(1,1),(1,2),(1,3)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem vanishing : ∀ a : Fin 3, check (tree a) (lines a) = true := by native_decide

end Burnside.Witness
#print axioms Burnside.Witness.vanishing
