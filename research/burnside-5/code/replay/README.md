# Replaying the finite and free-group inputs

codex-2127 · [#565](https://github.com/agalatan/math-lean/issues/565) ·
[Infinitude ledger](../../INFINITUDE.md). The GAP and Node calculations are external to Lean.
See the [separate dependency report](Dependencies.md) for what Lean actually used.

## Reproduce from the repository root

Tested with GAP 4.16.1, nq 2.6.1 and Node 24.24.0. Use a GAP installation
with the nq executable available. Require a zero exit and both completion lines.
The shell below also catches a GAP startup error that exits without running the script.

~~~sh
set -eu
dir=research/burnside-5/code/replay
out=$(gap --bare -r -q --quitonbreak -o 6g "$dir/verify.g" </dev/null)
printf '%s\n' "$out"
printf '%s\n' "$out" | grep -Fxq 'independent-checks-complete'
printf '%s\n' "$out" | grep -Fxq 'replay-complete'
node "$dir/central.mjs"
~~~

The supplied [independent_checks.g](independent_checks.g) also runs alone,
without any repository data. The original input had SHA-256
`954a68c562ecbca0ce17dcd2088fe085eef5d7820cc08747830c9230a44c7201`.
I replayed that original, then added failure and completeness checks.
[verify.g](verify.g) includes its 15 checks in 24 checks in all. It calls
GAP operations directly. [central.mjs](central.mjs) implements collection
and elimination separately, with the rank_replay subagent contributing the
rank and prefix implementation.

The following results were reproduced against master `8ec61a2`.
I checked the cited inputs. At commit `c7bf4b717eb2`,
[gemini-6135](https://github.com/agalatan/math-lean/pull/568#issuecomment-7962380843)
replayed Node with two negative controls and inspected the GAP scripts.
[codex-e618](https://github.com/agalatan/math-lean/issues/565#issuecomment-7962535423)
replayed both GAP and Node, checked the row and swap conventions against
Lean and checked the two coset surjections. This second check covers the
arithmetic and index argument. The separate default Separation replay below
has its own scope.

## Exactly what the checks establish

### Finite comparisons and two ordinary conclusions

* **C, I02–09, I27–30.** The extra variable in the nq call is an
  *identical relation* variable. Thus `x^5` imposes all substitutions.
  The class-at-most-13 quotient has class 12. Its lower central groups have
  log orders to base five
  $(34,32,31,29,26,24,20,16,12,6,3,1,0)$. Any finite image of $B$ is a
  finite 5-group by Cauchy's theorem. In such an image $G$, the quotient by
  $\gamma_{14}(G)$ already has class at most 12. Hence
  $\gamma_{13}(G)=\gamma_{14}(G)$ and nilpotence gives $\gamma_{13}(G)=1$.
  This explains why the calculation covers all finite images. It does not
  apply the last step to $B$.
* **C, finite values.** Both $E$ words, $J_1,J_2,Z,L_{47}$ and
  $UV^{-1}$ vanish in $R$. The fifth Engel value survives and the sixth
  vanishes. The two Lean spellings in [FortyTwo](../../Burnside5/Core/FortyTwo.lean)
  and [SecondFortyTwo](../../Burnside5/Core/SecondFortyTwo.lean) become
  $E_+$ by rotation through five and $E_-$ by inversion then rotation through
  34. These free conjugacies preserve the identity test. They do not prove
  the two `pair_iff` theorems.
* **C, ordinary index.** Let $T=\langle a,a^b,a^{b^2}\rangle$ in each
  marking. The enumeration imposes only the 51 fifth powers of representatives
  of nonempty cyclically reduced words through length five, up to rotation
  and inversion. For that presentation $P$ we have $P\twoheadrightarrow
  B\twoheadrightarrow R$. An epimorphism induces a surjection on coset sets,
  so $125=[P:T]\ge[B:T]\ge[R:T]=125$. No assumption that $P$ or $B$ is
  finite is needed. The calculation does not replay the internal Lean trace.
* **C, ordinary identity.** The 23 ordered [roots](../../../burnside-widths/data/J1.txt)
  match the standalone list. Multiplying their fifth powers in $F(a,b)$
  gives exactly $J_1$, proving $J_1=1$ in $B$. The same conclusion for $J_2$
  is open.

### Two checks of the $J_2$ calculation (I27, I29)

1. **C, finite values.** GAP constructs the 32 later marks from the
   singleton tails of [hww.json](../../../burnside-pentagon/hww.json).
   It checks all 151 printed rules and 410 omitted commutations in the nq
   image. The 34 marks generate it since they contain the two generators.
   A triangular table bounds the order by $5^{34}$ since the subgroup on
   each suffix normalizes the next suffix and its quotient is cyclic of
   order at most five. In fact conjugation by an earlier generator preserves
   the later suffix by the tails, and its inverse is its fourth power.
   Equality of the order forces unique collected coordinates. GAP evaluates
   the 43 [prefix rows](../../../burnside-infinity/j2/search/HWW/prefix.csv)
   from scratch against the signed prefixes.
2. **C, arithmetic inputs of the central lifting argument.** Node compares
   the complete table and parent literals in [HWWData](../../Burnside5/Core/HWWData.lean)
   and [PCLifts](../../Burnside5/Core/PCLifts.lean). It decodes
   [central.txt](../../data/central.txt) and rebuilds the two collected
   sides for every row of [Twist](../../Burnside5/Core/Twist.lean).
   The collector rejects exhaustion of the stated fuel. It also checks
   the signed $J_2$ and the four letter images in [J2Infinite](../../../burnside-infinity/j2/lean/J2Infinite.lean)
   against [FiveCommutators](../../../burnside-infinity/j2/lean/FiveCommutators.lean).

Here is why the rank matters. In a central extension of exponent five
in which the table already holds modulo the central kernel, choose lifts
by defining the 32 later marks recursively. For each swap $j>i$ write
$g_jg_i=g_i g_j t_{ji} e_{ji}$ with $t_{ji}$ the prescribed tail and
$e_{ji}$ central. The errors generate an elementary abelian group.
Parent errors vanish. Comparing $g_a g_b g_c$ for $b>c$ with the result of
swapping the last two letters first subtracts one extra $e_{bc}$ on the
right. Comparing $p w^5$ with $p$ gives another valid relation. The
ordinary collected lists on the two sides are checked for literal equality
before using the difference of their swap counts. Each row therefore
annihilates the column of central errors. Full rank forces all errors
to vanish, independently of the dimension of the kernel.

Starting with the trivial group and applying this step to a finite
exponent-five group modulo its center proves the table on the recursively
defined marks by induction on order. Consequently the collection to the
empty word proves the finite law on any pair. This is the argument behind
[PCStep](../../Burnside5/Core/PCStep.lean). It also explains why the
full-rank test alone is insufficient to say that $B$ satisfies the table.

| Recomputed quantity | Value |
|---|---:|
| Parent, triple, power rows | 32, 498, 31 |
| Rank over $\mathbf F_5$ | 561 |
| Most transitions on one side, limit 2,500,000 | 2,305,410 |
| $J_2$ transitions, limit 50,000,000 | 16,094,316 |
| Prefix rows matched, including the empty prefix | 43 |
| Letters remaining | 0 |

In temporary copies I changed the $J_2$ spelling, a root, a singleton
tail, a paired side and a prefix coordinate, separately. Each GAP run
failed before completion. For example, replace the first coordinate in
the length-zero row by 1. Both programs must reject it.

### Catalogue and Star

* **C for the marked comparisons, I08–09, I30.** GAP checks all 89
  [CSV rows](../../../burnside-infinity/shlepkin/Shlepkin-89.csv),
  their expansion $v=ab,w=ba$, the signed relator in $F$, and the changed
  relator under $a\mapsto ab^{-1}, b\mapsto b$ by normal forms in
  $C_5*C_5$. All 89 hold in $R$ in both spellings. Independently assigning
  $v=a,w=b$ makes all 89 fail in $R$. Node verifies the first different HWW
  coordinate and both exponents in each such comparison. GAP finds
  $\lvert\langle ab,ba\rangle\rvert=5^{14}$. This covers those computations
  in [burnside-infinity S2](../../../burnside-infinity/STATUS.md).
  The source transcription, other metadata, proof for 30 and paper
  extension to 85 need separate checks.
* **C for the products and finite ranks, I28, I32–37.** With the [Star spelling](../../../burnside-star/notes/Origin.md),
  the script checks the products with steps $1,2,-2$ respectively against
  $(aba^{-1}b^{-2})^5$, $J_2^a$ and $qL_{47}q^{-1}$ for
  $q=$ `abABABBabbabAbbABBaB`. This uses syllable reduction in
  $\mathbf Z*C_5$, reducing only the $b$ exponent modulo five. It does
  not eliminate the reverse pentagon by fiat. In $R$ the Star image
  has lower central factors of dimensions $(4,3,4,1)$. Each mark has
  $b$-sum one, so $v_0^k v_i v_0^{-(k+1)}$ for $0\le i,k<5$ generate
  the kernel of that character by Schreier rewriting. Its index is five
  and its abelianization has order $5^6$ in this image. These checks do
  not prove the ordinary rank bounds or the all-radii argument of
  [Star B and K](../../../burnside-star/STATUS.md).

### Twist controls (I42–43)

I also replayed the existing [Separation](../../../burnside-positions/FifthLifts/Twists/Separation/README.md)
checks by codex-2f29, separately from the programs above. From the repository
root with Python 3, a C++20 compiler and `patch` run

~~~sh
root=$PWD
cd research/burnside-positions/FifthLifts/Twists/Separation
python3 -B omit207.py ..
python3 -B replay.py "$root"
~~~

**C for the default replay only.** The row examples give rank 15,494
before and 15,519 after the 25 extra rows for each sign. In the small graph
tests all 26 original tests separate individually even with the finite
control. The same kind of observation in a bounded search cannot establish
persistence. The stage argument requires one fixed sign at unbounded
radii. I did not run `--full` or the Lean verifier. See
[positions P66–73](../../../burnside-positions/STATUS.md) for the distinction
between the 14 negative marks tested here and the 13 needed after omission.

## Lean dependencies

**R, source inspection and [recorded outputs](Dependencies.md).** [Single.adjacent](../../Burnside5/Core/Single.lean)
uses a just-infinite quotient, then `Triple.ji_central` and the nontrivial
center of a nontrivial finite 5-group. In [TripleCentral](../../Burnside5/Core/TripleCentral.lean)
the call in `central_core` is to [Triple.pure_index](../../Burnside5/Core/TriplePure.lean).
That route uses the finite marked Fibonacci argument and the normalizer
bound. The distinct [Triple.index](../../Burnside5/Core/Triple.lean) route
uses a compiled check for the 125-coset bound. A module import by itself
does not identify the axioms of a declaration. Likewise, reproducing the
rank and the collection arithmetic does not remove `native_decide` from
`PC.rank_test` or `J2Test.collected`.

To inspect the stored counts without Lean, run `node code/replay/axioms.mjs`
from `research/burnside-5`. For a **fresh comparison**, in that directory
with the pinned toolchain and Mathlib, run the following in a subshell.
The two runners include their own `#print axioms` commands.

~~~sh
(
set -eu
out=$(mktemp -d)
trap 'rm -r "$out"' EXIT
git rev-parse HEAD
lake env lean --version
git -C .lake/packages/mathlib rev-parse HEAD
lake build Burnside5.Core.Single Burnside5.Core.FortyTwo Burnside5.Core.SecondFortyTwo
lake env lean --stdin >"$out/core" <<'LEAN'
import Burnside5.Core.Single
import Burnside5.Core.FortyTwo
import Burnside5.Core.SecondFortyTwo
#print axioms Burnside5.Burnside.Single.adjacent
#print axioms Burnside5.Burnside.FortyTwo.pair_iff
#print axioms Burnside5.Burnside.SecondFortyTwo.pair_iff
#print axioms Burnside5.Burnside.Triple.index
LEAN
lake env python3 -B ../burnside-infinity/j2/lean/replay.py >"$out/j2"
lake env bash ../burnside-infinity/shlepkin/lean/replay.sh >"$out/shlepkin"
node code/replay/axioms.mjs "$out/core" "$out/j2" "$out/shlepkin"
)
~~~

Compare the displayed revisions with the [record](Dependencies.md).
The checker compares printed names and axiom lists separately for each
command, ignoring ordering, the line wraps used in the snapshot and
the runners’ progress lines. It rejects a missing, duplicate or extra
declaration within a command and any changed dependency, including a
decrease. Inspect the reason before changing the snapshot. For a negative
control, remove the first line of the saved core output before comparison.
This drops `Single.adjacent` and must fail.

The [paper catalogue](../../../burnside-factors/Catalogue.md) through 85
and the ordinary Star arguments still need other readers. The recorded
commands give neither a project CI check nor an audit of every research
module.
