-- Audit.lean
import BurnsideCocycles
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut decls : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`BurnsideCocycles).isPrefixOf mod then
      modules := modules + 1
      for n in data.constNames do
        decls := decls + 1
        let axioms ← collectAxioms n
        for a in axioms do
          unless #[`propext, `Classical.choice, `Quot.sound].contains a do
            throwError "Unexpected axiom {a} in {n}"
  unless modules == 39 do throwError "Expected 39 modules, found {modules}"
  logInfo m!"PASS. Audited {decls} declarations across {modules} modules."

open Burnside
#check regular_reduced_zero
#check regular_approximation
#check regular_inner_of_expands
#check betaOne_zero
#check betaOne_B25
#check bounded_or_proper
#check sharp_five
#check golden_sharp_example
#check prime_reduced_zero
#check square_row_zero
#print axioms Burnside.FreeBurnside.universal
#print axioms Burnside.FreeBurnside.exponent_eq
#print axioms Burnside.regular_reduced_zero
#print axioms Burnside.regular_approximation
#print axioms Burnside.regular_inner_of_expands
#print axioms Burnside.harmonicProjection_zero
#print axioms Burnside.harmonicTrace_zero
#print axioms Burnside.betaOne_zero
#print axioms Burnside.betaOne_free
#print axioms Burnside.betaOne_B25
#print axioms Burnside.regular_reduced_B25
#print axioms Burnside.mixing_B25
#print axioms Burnside.bounded_or_proper
#print axioms Burnside.sharp_five
#print axioms Burnside.golden_sharp_example
#print axioms Burnside.prime_reduced_zero
#print axioms Burnside.square_row_zero
#check regular_inner_of_finite_expansion
#check regular_fixed_or_folner
#check complex_regular_zero
#print axioms Burnside.regular_inner_of_finite_expansion
#print axioms Burnside.regular_fixed_or_folner
#print axioms Burnside.complex_regular_zero
