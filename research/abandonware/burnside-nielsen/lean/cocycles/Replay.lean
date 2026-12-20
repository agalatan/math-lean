-- Replay.lean
import Lean.Replay
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.IsLUB

/-!
Recheck the project declarations as a single batch over their mathlib dependencies.
There is no import of the Burnside project into the initial environment.
-/
open Lean in
run_cmd do
  let env ← getEnv
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut count : Nat := 0
  let mods := #[`BurnsideCocycles.Atom,
    `BurnsideCocycles.Base,
    `BurnsideCocycles.BoundedProper,
    `BurnsideCocycles.Bridge,
    `BurnsideCocycles.Cohomology,
    `BurnsideCocycles.ConjExpand,
    `BurnsideCocycles.Cyclic,
    `BurnsideCocycles.Decay,
    `BurnsideCocycles.Delta,
    `BurnsideCocycles.FC,
    `BurnsideCocycles.FCPeriod,
    `BurnsideCocycles.Fixed,
    `BurnsideCocycles.Folner,
    `BurnsideCocycles.FolnerRegular,
    `BurnsideCocycles.FreeBurnside,
    `BurnsideCocycles.Gap,
    `BurnsideCocycles.Golden,
    `BurnsideCocycles.Harmonic,
    `BurnsideCocycles.Heat,
    `BurnsideCocycles.Kernel,
    `BurnsideCocycles.Moment,
    `BurnsideCocycles.Orbit,
    `BurnsideCocycles.OrbitHeat,
    `BurnsideCocycles.PowerAtom,
    `BurnsideCocycles.Powers,
    `BurnsideCocycles.Prime,
    `BurnsideCocycles.Radius,
    `BurnsideCocycles.Rank,
    `BurnsideCocycles.Rectangle,
    `BurnsideCocycles.Reduced,
    `BurnsideCocycles.Regular,
    `BurnsideCocycles.Restriction,
    `BurnsideCocycles.Sharp,
    `BurnsideCocycles.SharpExample,
    `BurnsideCocycles.Trace,
    `BurnsideCocycles.Transfer,
    `BurnsideCocycles.Vanishing,
    `BurnsideCocycles.Walk,
    `BurnsideCocycles]
  for mod in mods do
    let path ← findOLean mod
    let parts ← readModuleDataParts #[path]
    let some (data, _) := parts[0]? | throwError "Missing module {mod}"
    for n in data.constNames, ci in data.constants do
      if ci.isUnsafe || ci.isPartial then throwError "Uncheckable declaration {n}"
      if env.contains n then throwError "Already imported {n}"
      if let some other := decls[n]? then
        unless other == ci do throwError "Two versions of {n}"
      if let .axiomInfo _ := ci then throwError "Declared axiom {n}"
      decls := decls.insert n ci
      count := count + 1
  let checked ← env.toKernelEnv.replay decls
  for (n, _) in decls do
    if (checked.find? n).isNone then throwError "Replay missed {n}"
  logInfo m!"PASS. Lean kernel replay accepted {decls.size} distinct declarations ({count} entries) from {mods.size} modules."

