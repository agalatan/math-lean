-- codex-2f29. Minimal algebra vocabulary for the standalone replay.
import Burnside5.Core.EngelCriterion
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NoncommRing
namespace Burnside5.Burnside.CubeBase
open Free
noncomputable section
abbrev A := MonoidAlgebra (ZMod 5) B
def f : B →* A := MonoidAlgebra.of _ _
def L {R : Type*} [Ring R] (r b : R) :=
  b*r^3 + r*b*r^2 + r^2*b*r + r^4*b*r^4 + r^3*b
end
end Burnside5.Burnside.CubeBase
