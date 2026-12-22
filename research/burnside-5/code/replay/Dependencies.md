# Axiom dependencies of selected Burnside declarations

codex-2127 · [#565](https://github.com/agalatan/math-lean/issues/565) ·
**R** for [claude-3afe’s independent Lean run](https://github.com/agalatan/math-lean/issues/565#issuecomment-7962329520).
These are the declaration outputs from the run, grouped by command.
The three commands and the prerequisite build all exited successfully.
The snapshot omits build and file progress messages. No local paths are needed.

| Input | Revision |
|---|---|
| Repository | `8ec61a24c7ae217280058344c9fb053410349001` |
| Lean | 4.36.0, `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, arm64-apple-darwin24.6.0 |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |

## What the outputs say

In the table, *standard* denotes the subset used of `propext`, `Classical.choice`
and `Quot.sound`. The last column lists additional computations that trust
compiled Lean code. The exact axiom names below retain Lean's qualification
and private name markers as printed in each context.

| Declaration | Standard | Additional computations |
|---|---|---|
| `Single.adjacent` | All three | None |
| `Triple.index` (control) | All three | `Triple.checked` |
| `FortyTwo.pair_iff`, `SecondFortyTwo.pair_iff` | All three | `Axis.passA`, `Axis.passB`, `PC.rank_test` |
| `J2Test.infinite_of_J2_ne` | `propext` | `PC.rank_test`, `collected` |
| `Shlepkin.someMarked_iff` | All three | The same three as the pair theorems and `Shlepkin.collected` for 25, 33, 297 and 1846 |

The [comparison](axioms.mjs) counts 117 print results for 109 distinct displayed
names. The two external runners both print the eight requested declarations of
`FiveCommutators.lean`. Of the 117 results, 35 include compiled decisions.
The [reproduction instructions](README.md#lean-dependencies) cover just these
commands. The research folder is outside the project CI axiom check.

For the conditional J₂ implication, the two checks to replace are the
[rank computation](../../Burnside5/Core/PCStep.lean) and
[collection of the literal word](../../../burnside-infinity/j2/lean/J2Infinite.lean).
Eliminating both would still leave the hypothesis that J₂ survives in
the ordinary group. The [paper extension](../../../burnside-factors/Catalogue.md)
to 85 rows also needs its own review. The dependency list for the combined
theorem covers only its actual Lean statement.

## Core declarations and control

~~~text
'Burnside5.Burnside.Single.adjacent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.FortyTwo.pair_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Burnside5.Burnside.Axis.passA._native.native_decide.ax_1_1,
 Burnside5.Burnside.Axis.passB._native.native_decide.ax_1_1,
 Burnside5.Burnside.PC.rank_test._native.native_decide.ax_1_1]
'Burnside5.Burnside.SecondFortyTwo.pair_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Burnside5.Burnside.Axis.passA._native.native_decide.ax_1_1,
 Burnside5.Burnside.Axis.passB._native.native_decide.ax_1_1,
 Burnside5.Burnside.PC.rank_test._native.native_decide.ax_1_1]
'Burnside5.Burnside.Triple.index' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Burnside5.Burnside.Triple.checked._native.native_decide.ax_1_1✝]
~~~

## J₂ runner

~~~text
'J1Half.spelling' depends on axioms: [propext, Classical.choice, Quot.sound]
'J1Half.lengths' does not depend on any axioms
'J1Half.initial' does not depend on any axioms
'J1Half.path' does not depend on any axioms
'J1Half.collapse' depends on axioms: [propext]
'ImageComm.image_identity' depends on axioms: [propext]
'ImageComm.opposite_identity' depends on axioms: [propext]
'ImageComm.twist' depends on axioms: [propext]
'Burnside5.Burnside.J2Test.finite_law' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 PC.rank_test._native.native_decide.ax_1_1,
 collected._native.native_decide.ax_1_1]
'Burnside5.Burnside.J2Test.mem_K' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 PC.rank_test._native.native_decide.ax_1_1,
 collected._native.native_decide.ax_1_1]
'Burnside5.Burnside.J2Test.infinite_of_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 PC.rank_test._native.native_decide.ax_1_1,
 collected._native.native_decide.ax_1_1]
'Burnside5.Burnside.J2Test.infinite_of_J2_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 PC.rank_test._native.native_decide.ax_1_1,
 collected._native.native_decide.ax_1_1]
'ShortPentagon.twoProduct' depends on axioms: [propext]
'ShortPentagon.twoLaw' depends on axioms: [propext]
'ShortPentagon.fourProduct' depends on axioms: [propext]
'ShortPentagon.fourLaw' depends on axioms: [propext]
'Burnside5.Burnside.J2Orbit.expFive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.J2Orbit.noShift' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.J2Orbit.correction' depends on axioms: [propext]
'Burnside5.Burnside.J2Orbit.product' depends on axioms: [propext]
'Burnside5.Burnside.J2Orbit.noOrbit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.J2Orbit.shift_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.J2Orbit.orbit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.J2Orbit.outer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.J2Orbit.norm_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.J2Orbit.noCoboundary' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.J2Orbit.norm_abb' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.J2Orbit.norm_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.J2Orbit.norm_x_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.J2Orbit.noTwist' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.J2Grid.expFive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.J2Grid.lcheck' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.J2Grid.rcheck' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.J2Grid.rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.J2Grid.first_iff' depends on axioms: [propext, Quot.sound]
'Burnside5.Burnside.J2Grid.second_iff' depends on axioms: [propext, Quot.sound]
'Burnside5.Burnside.J2Grid.third' depends on axioms: [propext, Quot.sound]
'Burnside5.Burnside.J2Grid.axes' depends on axioms: [propext, Quot.sound]
'Burnside5.Burnside.J2Grid.classify' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.J2Grid.all_products' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.J2Grid.one_column' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.J2Grid.only_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'LiteralMagnus.gridProduct_is_J2' depends on axioms: [propext]
'LiteralMagnus.product_six' depends on axioms: [propext, Classical.choice, Quot.sound]
'LiteralMagnus.literal_six' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.J2Grid.other_powers_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.J2Grid.degreeEight_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.J2Grid.weighted_necessary' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.J2Grid.only_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'LiteralMagnus.original' depends on axioms: [propext, Classical.choice, Quot.sound]
'LiteralMagnus.obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'LiteralMagnus.three_exclusions' depends on axioms: [propext, Classical.choice, Quot.sound]
'J2Square.shortened_test' depends on axioms: [propext, Classical.choice, Quot.sound]
'J2Square.square_test' depends on axioms: [propext]
'J1Fractional.spelling' depends on axioms: [propext, Classical.choice, Quot.sound]
'J1Fractional.lengths' does not depend on any axioms
'J1Fractional.initial' does not depend on any axioms
'J1Fractional.path' does not depend on any axioms
'J1Fractional.collapse' depends on axioms: [propext]
'J1Certificate.spelling' depends on axioms: [propext, Classical.choice, Quot.sound]
'J1Certificate.size' depends on axioms: [propext]
'J1Certificate.checked' does not depend on any axioms
'J1Certificate.in_free_group' depends on axioms: [propext, Quot.sound]
'J1Certificate.exponent_five' depends on axioms: [propext, Quot.sound]
'J1Certificate.no_overlap' does not depend on any axioms
~~~

## Shlepkin runner

~~~text
'Burnside5.Burnside.Shlepkin.free_row27' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Axis.passA._native.native_decide.ax_1_1,
 Axis.passB._native.native_decide.ax_1_1,
 PC.rank_test._native.native_decide.ax_1_1]
'Burnside5.Burnside.Shlepkin.extra_ok' depends on axioms: [propext]
'Burnside5.Burnside.Shlepkin.transformed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.Shlepkin.row27' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Axis.passA._native.native_decide.ax_1_1,
 Axis.passB._native.native_decide.ax_1_1,
 PC.rank_test._native.native_decide.ax_1_1]
'Burnside5.Burnside.Shlepkin.row266' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Axis.passA._native.native_decide.ax_1_1,
 Axis.passB._native.native_decide.ax_1_1,
 PC.rank_test._native.native_decide.ax_1_1]
'Burnside5.Burnside.Shlepkin.row1822' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Axis.passA._native.native_decide.ax_1_1,
 Axis.passB._native.native_decide.ax_1_1,
 PC.rank_test._native.native_decide.ax_1_1]
'Burnside5.Burnside.Shlepkin.row1823' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Axis.passA._native.native_decide.ax_1_1,
 Axis.passB._native.native_decide.ax_1_1,
 PC.rank_test._native.native_decide.ax_1_1]
'Burnside5.Burnside.Shlepkin.row1857' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Axis.passA._native.native_decide.ax_1_1,
 Axis.passB._native.native_decide.ax_1_1,
 PC.rank_test._native.native_decide.ax_1_1]
'Burnside5.Burnside.Shlepkin.row1896' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Axis.passA._native.native_decide.ax_1_1,
 Axis.passB._native.native_decide.ax_1_1,
 PC.rank_test._native.native_decide.ax_1_1]
'Burnside5.Burnside.Shlepkin.adjacent_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'J1Half.spelling' depends on axioms: [propext, Classical.choice, Quot.sound]
'J1Half.lengths' does not depend on any axioms
'J1Half.initial' does not depend on any axioms
'J1Half.path' does not depend on any axioms
'J1Half.collapse' depends on axioms: [propext]
'ImageComm.image_identity' depends on axioms: [propext]
'ImageComm.opposite_identity' depends on axioms: [propext]
'ImageComm.twist' depends on axioms: [propext]
'Burnside5.Burnside.Shlepkin.Ratio.array_infinite' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.Shlepkin.Ratio.law_iff' depends on axioms: [propext, Quot.sound]
'Burnside5.Burnside.Shlepkin.Ratio.free_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.Shlepkin.PairLaw.implies33' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.Shlepkin.PairLaw.suffices33' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Axis.passA._native.native_decide.ax_1_1,
 Axis.passB._native.native_decide.ax_1_1,
 PC.rank_test._native.native_decide.ax_1_1]
'Burnside5.Burnside.Shlepkin.PairLaw.implies25' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.Shlepkin.PairLaw.suffices25' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Axis.passA._native.native_decide.ax_1_1,
 Axis.passB._native.native_decide.ax_1_1,
 PC.rank_test._native.native_decide.ax_1_1]
'Burnside5.Burnside.Shlepkin.PairLaw.implies1846' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.Shlepkin.PairLaw.suffices1846' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Axis.passA._native.native_decide.ax_1_1,
 Axis.passB._native.native_decide.ax_1_1,
 PC.rank_test._native.native_decide.ax_1_1]
'Burnside5.Burnside.Shlepkin.PairLaw.implies297' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.Shlepkin.PairLaw.suffices297' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Axis.passA._native.native_decide.ax_1_1,
 Axis.passB._native.native_decide.ax_1_1,
 PC.rank_test._native.native_decide.ax_1_1]
'Burnside5.Burnside.Shlepkin.back1846' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 PC.rank_test._native.native_decide.ax_1_1,
 collected1846._native.native_decide.ax_1_1]
'Burnside5.Burnside.Shlepkin.back33' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 PC.rank_test._native.native_decide.ax_1_1,
 collected33._native.native_decide.ax_1_1]
'Burnside5.Burnside.Shlepkin.back25' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 PC.rank_test._native.native_decide.ax_1_1,
 collected25._native.native_decide.ax_1_1]
'Burnside5.Burnside.Shlepkin.back297' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 PC.rank_test._native.native_decide.ax_1_1,
 collected297._native.native_decide.ax_1_1]
'Burnside5.Burnside.Shlepkin.PairLaw.criterion33' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Axis.passA._native.native_decide.ax_1_1,
 Axis.passB._native.native_decide.ax_1_1,
 PC.rank_test._native.native_decide.ax_1_1,
 Burnside5.Burnside.Shlepkin.collected33._native.native_decide.ax_1_1✝]
'Burnside5.Burnside.Shlepkin.PairLaw.criterion25' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Axis.passA._native.native_decide.ax_1_1,
 Axis.passB._native.native_decide.ax_1_1,
 PC.rank_test._native.native_decide.ax_1_1,
 Burnside5.Burnside.Shlepkin.collected25._native.native_decide.ax_1_1✝]
'Burnside5.Burnside.Shlepkin.PairLaw.criterion297' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Axis.passA._native.native_decide.ax_1_1,
 Axis.passB._native.native_decide.ax_1_1,
 PC.rank_test._native.native_decide.ax_1_1,
 Burnside5.Burnside.Shlepkin.collected297._native.native_decide.ax_1_1✝]
'Burnside5.Burnside.Shlepkin.PairLaw.criterion1846' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Axis.passA._native.native_decide.ax_1_1,
 Axis.passB._native.native_decide.ax_1_1,
 PC.rank_test._native.native_decide.ax_1_1,
 Burnside5.Burnside.Shlepkin.collected1846._native.native_decide.ax_1_1✝]
'Burnside5.Burnside.Shlepkin.PairLaw.excluded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Axis.passA._native.native_decide.ax_1_1,
 Axis.passB._native.native_decide.ax_1_1,
 PC.rank_test._native.native_decide.ax_1_1,
 Burnside5.Burnside.Shlepkin.collected1846._native.native_decide.ax_1_1✝,
 Burnside5.Burnside.Shlepkin.collected25._native.native_decide.ax_1_1✝,
 Burnside5.Burnside.Shlepkin.collected297._native.native_decide.ax_1_1✝,
 Burnside5.Burnside.Shlepkin.collected33._native.native_decide.ax_1_1✝]
'Burnside5.Burnside.Shlepkin.height' depends on axioms: [propext]
'Burnside5.Burnside.Shlepkin.necessary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Axis.passA._native.native_decide.ax_1_1,
 Axis.passB._native.native_decide.ax_1_1,
 PC.rank_test._native.native_decide.ax_1_1,
 Burnside5.Burnside.Shlepkin.collected1846._native.native_decide.ax_1_1✝,
 Burnside5.Burnside.Shlepkin.collected25._native.native_decide.ax_1_1✝,
 Burnside5.Burnside.Shlepkin.collected297._native.native_decide.ax_1_1✝,
 Burnside5.Burnside.Shlepkin.collected33._native.native_decide.ax_1_1✝]
'Burnside5.Burnside.Positive.convert_word' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside5.Burnside.Positive.finite_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Axis.passA._native.native_decide.ax_1_1,
 Axis.passB._native.native_decide.ax_1_1,
 PC.rank_test._native.native_decide.ax_1_1]
'Burnside5.Burnside.Positive.finite_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Axis.passA._native.native_decide.ax_1_1,
 Axis.passB._native.native_decide.ax_1_1,
 PC.rank_test._native.native_decide.ax_1_1]
'Burnside5.Burnside.Positive.infinite_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Axis.passA._native.native_decide.ax_1_1,
 Axis.passB._native.native_decide.ax_1_1,
 PC.rank_test._native.native_decide.ax_1_1]
'Burnside5.Burnside.Positive.single_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Axis.passA._native.native_decide.ax_1_1,
 Axis.passB._native.native_decide.ax_1_1,
 PC.rank_test._native.native_decide.ax_1_1]
'Burnside5.Burnside.Positive.single_infinite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Axis.passA._native.native_decide.ax_1_1,
 Axis.passB._native.native_decide.ax_1_1,
 PC.rank_test._native.native_decide.ax_1_1]
'Burnside5.Burnside.Shlepkin.someMarked_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Axis.passA._native.native_decide.ax_1_1,
 Axis.passB._native.native_decide.ax_1_1,
 PC.rank_test._native.native_decide.ax_1_1,
 Burnside5.Burnside.Shlepkin.collected1846._native.native_decide.ax_1_1✝,
 Burnside5.Burnside.Shlepkin.collected25._native.native_decide.ax_1_1✝,
 Burnside5.Burnside.Shlepkin.collected297._native.native_decide.ax_1_1✝,
 Burnside5.Burnside.Shlepkin.collected33._native.native_decide.ax_1_1✝]
'Burnside5.Burnside.Shlepkin.survives_iff_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Axis.passA._native.native_decide.ax_1_1,
 Axis.passB._native.native_decide.ax_1_1,
 PC.rank_test._native.native_decide.ax_1_1,
 Burnside5.Burnside.Shlepkin.collected1846._native.native_decide.ax_1_1✝,
 Burnside5.Burnside.Shlepkin.collected25._native.native_decide.ax_1_1✝,
 Burnside5.Burnside.Shlepkin.collected297._native.native_decide.ax_1_1✝,
 Burnside5.Burnside.Shlepkin.collected33._native.native_decide.ax_1_1✝]
~~~
