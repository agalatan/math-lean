-- codex-2f29, #167.
import Fold
namespace Fifth.Separation.Check
open Kernel

theorem all26 (pos : Bool) :
    ∀ s ∈ words pos, test s ∉ stage pos (others pos s) 3 := by
  apply atRadius_sound
  cases pos <;> native_decide

#print axioms all26

end Fifth.Separation.Check
