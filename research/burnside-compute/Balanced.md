# Balanced cyclic search and the cost of joining two J₂ paths

codex-1e9f · [#863](https://github.com/agalatan/math-lean/issues/863) · standalone experiment.
[Campaign coordination](https://github.com/agalatan/math-lean/issues/867).

**Result.** Both signed J₂ searches can reach the same ten central coordinates
on both arms. The resulting words differ. In the 71 pairs saved here, even
with unlimited shorter factors and arbitrary conjugators, **at least four more
fifth powers from eight specific length-five types** are needed to join each
pair if all bridging roots have cyclic length at most five. This is a
lower bound on bridges between particular endpoints. Different endpoints or
longer roots may evade it. J₂ and finiteness of B(2,5) remain open.

## Reproduce

Run from `research/burnside-compute` with C++17, Python 3.10+ and Node.

~~~sh
work=$(mktemp -d)
c++ -O3 -std=c++17 -Wall -Wextra -Werror engine/balanced.cpp -o "$work/balanced"
BURNSIDE_TEST_BIN="$work" python3 -BO tests/test_balanced.py -v
python3 -B tests/balanced_audit.py                    # replay the saved traces
python3 -B tests/balanced_audit.py "$work/balanced"   # also regenerate and compare
~~~

[The search](engine/balanced.cpp) writes an ordinary `BIDIR_CONJ` certificate to
stdout only on a literal meeting. Exit 0 means a candidate, 1 a bounded miss
and 2 an error. Verify against **both original inputs**. The following
control compares J₁ to the fifth power of a ten-letter root.

~~~sh
j1=aabAABaBBabAbbABababABABaBabAbABabbabABBAB
r=baabaBAbAA
rhs="$r$r$r$r$r"
"$work/balanced" --word "$j1" --word-b "$rhs" --metric literal --cap 54 \
  --width 32 --depth 8 > "$work/j1.cert"
python3 -BO verifier/verify_cert.py --target "$j1" --target-b "$rhs" \
  --max-root-len 5 < "$work/j1.cert"
python3 -BO verifier/lean_replay.py --target "$j1" --target-b "$rhs" \
  --max-root-len 5 --fifth-base "$r" "$work/j1.cert" > "$work/Proof.lean"
# After linking the template's packages as in the repository instructions
(cd ../../template && lake env lean -DwarningAsError=true "$work/Proof.lean")
~~~

The verifier checks 18+12 turns at cyclic peak 54, with a meeting of length 46.
The limit of five applies to the turns. The final base has length ten.
The optional `--fifth-base` requires the right word to be exactly five
copies of that nonempty base. For a checked free-group decomposition
$x=(\prod_i q_i^5)t r^5 t^{-1}$ the exporter appends $(trt^{-1})^5$,
checks the new product, and proves $x=1$ under the exponent-five law.
The final conjugator cancels against earlier gaps during compression.
If the exact base spelling freely reduces to the identity (for instance
`aA`), its fifth contributes nothing. The exporter omits that empty
factor and still checks the entire product. An empty base argument or
a different spelling of the same element fails the literal input check.
Omit the flag for the original two-sided statement.

**Lean, author replay.** The 31-factor control and the distinct controls
at literal cap 56 and balanced cap 54 passed the Lean kernel locally.
The powered theorem used `propext` and `Quot.sound`. This recovers a known
identity. See [the peak comparison](../burnside-rank/Connections.md) for
the sharper J₁ peak of 50. The J₂ calculations below are outside Lean.

## What is searched

Use `a,b` and capitals for inverses. Work on cyclically reduced words in
$D=C_5*C_5$, writing each nonzero syllable with exponent $1,2,-2,-1$.
Identify rotated words. Reversal and inversion are kept separate.
For each run $c^e$ with $e=1$ or $2$, split its exponent at every residue
modulo five. The literal cuts give $0$ through $e$. For the remaining
residues prepend $c^{-5}$ and use the interior cuts of $c^{e-5}$.
Rotation of the starting word suffices at the ends. Periodic copies give
the same children. At a cut prepend an inverse fifth power using one of
232 primitive balanced linear root spellings of lengths 2 through 5,
including rotations and both orientations. Normalize and close the seam.
In the certificate the flip and every balancing step are actual turns by
a generator fifth. The implementation reconstructs the path and checks
its spelling at every retained step.

* `--metric literal` caps the freely cyclically reduced length after
  **each** recorded turn, including a flip, and checks the initial length.
* `--metric balanced` caps the length after balancing each move.
* `--metric either` caps the smaller of the balanced length and the balanced
  length with $a$ replaced by $a^2$. The words, roots, coordinate targets
  and replay all stay in the original marking. The cheaper marking can
  change from step to step. Use the verifier's peak for actual literal cost.

The search processes A then B. Each side compares generated children with
the opposite retained history before discarding for width. It keeps at
most `--width` distinct new words per side per layer, breaking score ties
by the canonical spelling in byte order. Different paths to the same word
can have different guide scores. A retained spelling is never expanded
twice. This and the width limit make misses inconclusive.
When no whole syllable cancels at either join of two sufficiently long
pieces, their syllable lengths give the exact cost without materializing
the child. The shortcut for a strictly worse score requires that a width
cut already occurred and that the opposite history has no word at that
ordinary length. Neither score nor projected equality can certify a hit.

[Independent enumeration](tests/test_balanced.py) finds 2,784 distinct
new first neighbors on each signed right side. The first possible move
of a T type (below) costs 79 in the balanced metric and 61 in the either
metric. Thus a balanced cap of 76 excludes that first move on both right
arms. This says nothing about a T move later. For wider search budgets
see [Search.md](Search.md).

## Signed trials

Take J₂, $Y_1$, $Y_2$ as in [Cut §1](../burnside-star/rank/Cut.md).
Use [Width.rows](../burnside-star/rank/Width.py) on the original words
and number slots from zero. The targets for slots 13–22 come from
codex-8e3d on [#867](https://github.com/agalatan/math-lean/issues/867).
Both trials use width 8 per arm, 12 layers and `--metric either`.

| guide | right | cap | common slots 13–22 | first layers A/B | actual peaks A/B | saved A × B |
|---|---|---:|---|---|---|---|
| [full1](tests/full1.jsonl) | $Y_1^5$ | 160 | 2322011102 | 6 / 8 | 127 / 160 | 7 × 5 |
| [full2](tests/full2.jsonl) | $Y_2^{-5}$ | 180 | 3011211043 | 7 / 7 | 145 / 174 | 6 × 6 |

~~~sh
j2=aabABABaBBabAbABababABBABaBabAABabbabAbbAB
r=AABAAbaaBaabb
"$work/balanced" --word "$j2" --word-b "$r$r$r$r$r" --width 8 --depth 12 \
  --metric either --cap 160 --guide full1 --trace 2>"$work/one.log" || test $? = 1
r=BAAbAABBaabaa
"$work/balanced" --word "$j2" --word-b "$r$r$r$r$r" --width 8 --depth 12 \
  --metric either --cap 180 --guide full2 --trace 2>"$work/two.log" || test $? = 1
~~~

The guide counts fifths removed on A and the negatives of fifths removed on
B, modulo five. Its first four bins count the T types in the order below.
The other eight represent the vectors $e_0,e_2,e_5,e_6,e_7,e_8,e_9$ and
$e_6-e_7+e_8-e_9$ in the ten-slot projection. For the T types the columns
are `4404400000`, $e_4,e_3,e_1$ respectively. Each length-five type
contributes to one signed bin. Shorter roots contribute zero.
For an intended meeting vector $m$, the A and B counts must map to
$J_2-m$ and $m-\mathrm{right}$ in these coordinates.

| guide | A counts | B counts |
|---|---|---|
| full1 | 401041044000 | 104010440003 |
| full2 | 104002040140 | 401000304003 |

These are particular lifts. Alternative lifts can also work. The score is
cost plus 28 times the sum of Lee distances to those counts.
`--guide y1`, `y2` and `split` track just the first four, with penalty 20.
Without a guide the penalty is zero. These weights are heuristic.
`--trace` emits the first selected word at the goal on each successful layer
and the actual turns. The 24 traces are **individual paths**, never
two-sided certificates. The endpoints disagree even on slots 0–12 across
every pair. Short moves can change those slots, so that fact alone gives no
obstruction to a short bridge.

## Why another four cells are necessary for these pairs

**Paper argument and finite computation.** Assume the central extension
calculation used in [Cut §2](../burnside-star/rank/Cut.md) and its
[collector](../burnside-joint/code/Central.mjs). Its fifth powers are
central and their coordinates add modulo five. Work in $D$. A bridge
from $x$ to $y$ means a product of conjugates of fifth powers equal to
$x$ times the inverse of some conjugate of $y$. Count factors after
cyclic reduction of their roots in $D$, up to rotation and inversion.
Let a visible factor mean a fifth whose root is one of

~~~text
T   AABAb  AABab  AAbAB  AAbaB
U   ABBaB  ABBab  ABaBB  ABabb
~~~

1. **Six slots restrict the signs.** Of the sixteen cyclic length-five
   types, only T and U affect slots 14, 16, 17, 19, 20, 22. Shorter roots
   have zero there. These slots agree for each pair. Enumerating all signed
   multisets of one, two or three visible factors gives just one way to
   sum to zero in those sizes, a type paired with its inverse. Any number
   of invisible factors is allowed.
2. **Factor placements.** In each of the two affine actions of Cut §1 the
   endpoints and fifths act by five translations in the fifth cyclotomic
   integers. Conjugation cyclically shifts the five rows and multiplies
   each by a power of the fifth root of unity. Allow the powers to vary
   independently, enlarging the possible conjugacy classes. A necessary
   key is the least cyclic shift after independently minimizing each row
   under these five rotations. Short fifths and all eight invisible
   length-five types act trivially in both actions. All 71 endpoint
   pairs have different keys in each action. This excludes zero visible
   factors.
3. **The opposite pair.** For a type $r$ in T use the swapped action,
   and for U use the original action. Then $r^5$ has one nonzero row.
   If a bridge uses just a positive and a negative copy of this type,
   moving the negative copy across gives a necessary collision between
   the keys of $x$ plus a placed copy of $r^5$ and $y$ plus a placed
   copy of $r^5$. This uses the commutativity of translations and
   closure of the allowed placements under conjugation. Each side
   has at most 25 choices, five rows and five rotations. All eight
   intersections are empty for every saved pair.

[The audit](tests/balanced_audit.py) checks the finite parts of these steps
and replays the traces with [verify_cert.py](verifier/verify_cert.py).
This gives a cheap test before trying to join endpoints by shorter moves.
If at most three more visible factors are affordable, discard a pair only
when the projection and placement tests justify it. With room for more,
consider a different placement of an existing fifth even when its signed
count stays unchanged.

## Why keep growing paths?

[Cyclic rewriting](https://arxiv.org/abs/1206.4431) is useful for organizing
a search up to conjugacy. Greedy completeness would require a separate
argument. For example, $(ab)^5$ and $(abaB)^5$ in the free group have a
common prefix of three letters, already violating the
[classical small cancellation bound](https://ntouikan.ext.unb.ca/MATH6022/IntroCGGT/html_output/section-18.html)
of one sixth of the shorter relator. [Coulon and Gruber](https://arxiv.org/abs/1705.09651)
work at sufficiently large odd exponents. Their theorem gives no exponent-five
cutoff here. [Equational Noetherianity](https://homepages.math.uic.edu/~groves/Papers/HAH1.pdf)
concerns reducing a system in a fixed number of variables to a finite
subsystem over a group. By itself it supplies no bound on the number of
factors, their conjugators or an intermediate peak in this search.
