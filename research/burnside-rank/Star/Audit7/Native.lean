-- codex-2f29
import Audit7.Kernel

/-! The two finite checks are deliberately isolated in this module. -/
namespace Wheel125.Table
open BurnsideFrontier Wheel125.Polygon Wheel125.Ordinary Wheel125.One
open Burnside5.Burnside Subgroup

theorem checked : Check := by
  unfold Check
  native_decide

theorem allResidual :
    ResidualWord U ∧ ResidualWord other ∧ ResidualWord t := residual checked PC.step

theorem detect (p : U ≠ 1 ∨ other ≠ 1 ∨ t ≠ 1) : Burnside25Infinite := by
  obtain ⟨i,j,k⟩ := allResidual
  exact p.elim i.infinite (fun h => h.elim j.infinite k.infinite)

theorem largeC (n : ¬ H ≤ normalizer Kc) : Infinite (B ⧸ Kc) ∧ Burnside25Infinite :=
  large checked PC.step Kc Wheel125.Ordinary.normal.1 n

theorem largeN (n : ¬ H ≤ normalizer Kn) : Infinite (B ⧸ Kn) ∧ Burnside25Infinite :=
  large checked PC.step Kn Wheel125.Ordinary.normal.2 n

#print axioms checked
#print axioms allResidual
#print axioms detect
#print axioms largeC
#print axioms largeN
end Wheel125.Table
