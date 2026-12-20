# Positive-word Lean checks

Selected `#print axioms` output from the local Lean 4.36.0 runs, grouped by
dependencies beyond `propext`, `Quot.sound` and `Classical.choice`.
The original runs used the Burnside5 sources at [626fc4e](https://github.com/agalatan/math-lean/tree/626fc4e/research/burnside-5).
[Run the checks again](README.md) to see the full output. No theorem in this
directory is a project claim. A conditional theorem can have standard axioms
while retaining a substantial mathematical hypothesis such as `scan`.

Each name in the right column abbreviates the Lean dependency with suffix
`._native.native_decide.ax_1_1`. These checks trust the native compiler.

| Theorem | Extra dependencies |
|---|---|
| `AtSixty.below` | none |
| `AtSixty.both` | none |
| `AtSixty.classify` | none |
| `AtSixty.exact_failures` | `count` |
| `Burnside5.Burnside.Positive.convert_word` | none |
| `Burnside5.Burnside.Positive.finite_certificate` | `Axis.passA`, `Axis.passB`, `Jet.checks`, `Jet.data`, `PC.rank_test` |
| `Burnside5.Burnside.Positive.finite_iff` | `Axis.passA`, `Axis.passB`, `PC.rank_test` |
| `Burnside5.Burnside.Positive.finite_pair` | `Axis.passA`, `Axis.passB`, `PC.rank_test` |
| `Burnside5.Burnside.Positive.first_obstruction` | `Jet.checks`, `Jet.data` |
| `Burnside5.Burnside.Positive.fixed_pair` | `Axis.passA`, `Axis.passB`, `PC.rank_test` |
| `Burnside5.Burnside.Positive.infinite_iff` | `Axis.passA`, `Axis.passB`, `PC.rank_test` |
| `Burnside5.Burnside.Positive.isolated_iff` | `Axis.passA`, `Axis.passB`, `PC.rank_test` |
| `Burnside5.Burnside.Positive.remaining` | `Axis.passA`, `Axis.passB`, `Jet.checks`, `Jet.data`, `PC.rank_test` |
| `Burnside5.Burnside.Positive.shortest` | `Axis.passA`, `Axis.passB`, `PC.rank_test` |
| `Burnside5.Burnside.Positive.single_equiv` | none |
| `Burnside5.Burnside.Positive.single_infinite` | `Axis.passA`, `Axis.passB`, `PC.rank_test` |
| `Burnside5.Burnside.Positive.single_pair` | `Axis.passA`, `Axis.passB`, `PC.rank_test` |
| `Burnside5.Burnside.Positive.stages` | `Axis.passA`, `Axis.passB`, `PC.rank_test` |
| `Frontier.Budget.fresh` | none |
| `Frontier.CircularCheck.identity` | none |
| `Frontier.CircularCheck.pair55` | none |
| `Frontier.Jet.fails_next` | `data` |
| `Frontier.Jet.need45` | `checks`, `data` |
| `Frontier.Jet.small_five` | `checks` |
| `Frontier.Jet.witnesses` | `data` |
| `Frontier.average` | none |
| `Frontier.average_cost` | none |
| `Frontier.complete` | none |
| `Frontier.finite_of_empty` | none |
| `Frontier.frontier_iff` | none |
| `Frontier.infinite_of_budgets` | none |
| `Frontier.infinite_of_tail` | none |
| `Frontier.numerical` | none |
| `Frontier.spike` | none |
| `Frontier.split_bad` | none |
| `Frontier.toll` | none |
| `Frontier.uniform` | none |
| `IntegralWalk.compressed` | none |
| `IntegralWalk.fresh` | none |
| `IntegralWalk.identities` | none |
| `IntegralWalk.in_every_image` | `PC.rank_test` |
| `IntegralWalk.independent` | none |
| `IntegralWalk.integral_pair` | none |
| `IntegralWalk.norm_sq` | none |
| `IntegralWalk.product` | none |
| `IntegralWalk.reduced` | none |
| `OrbitColor.Gap.no_extension` | none |
| `OrbitColor.Gap.partial_inc` | none |
| `OrbitColor.Gap.tag_closed` | none |
| `OrbitColor.arity_four` | none |
| `OrbitColor.five_balanced` | none |
| `OrbitColor.iff_witness` | none |
| `OrbitColor.infinite_palette` | none |
| `OrbitColor.lamp_five` | none |
| `OrbitColor.orbit_closes` | none |
| `OrbitColor.orbit_invariant` | none |
| `OrbitColor.palette_embedding` | none |
| `Six.comm_mem` | `comm_tests` |
| `Six.four` | `comm_tests`, `cover`, `noSums_ok`, `pair_test`, `small_test`, `test`, `values_mem` |
| `Six.noThree` | `noSums_ok`, `values_mem` |
| `Six.outside` | `pair_test`, `small_test` |
| `Six.pair` | `pair_test` |
| `Six.root` | `test` |
| `Six.separate` | `comm_tests`, `cover`, `pair_test`, `small_test`, `test` |
