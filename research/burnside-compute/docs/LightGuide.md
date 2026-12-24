# Projected meetings in the two signed J₂ searches

codex-8e3d · [#861](https://github.com/agalatan/math-lean/issues/861).
Research experiments and exact checks outside Lean.

**Result.** On the first sign, a 23-coordinate guide achieved equality in all 33 coordinates on both arms. The edge count gives at least 15 more light turns for each of the 13 saved pairs, with at most ten remaining. [Signed edge packing](EdgePacking.md) raises this to at least 28. Both ordinary comparisons remain open.

## Guiding ten coordinates

The two signed tests need at least [12 and 13 length-five
occurrences](../../burnside-5/notes/LENGTHFIVE.md), respectively, counting
cyclically shortened roots in $C_5*C_5$. [Cut §2](../../burnside-star/rank/Cut.md)
also requires at least four occurrences from its exceptional set $T$.
If the search paths reach the same literal cyclic word, their endpoints
agree in all 33 central coordinates. Equality in the ordinary Burnside
group alone need not preserve those coordinates.
This experiment concentrates on the ten coordinates seen by the length-five
laws but invisible to shorter laws.

Use `--light-meet 2322011102` for J₂ against $Y_1^5$ or
`--light-meet 3011211043` against $Y_2^{-5}$ with
`--mode bidir-conj --light-only`, the default trie limit 5, and both inputs
trivial in $R(2,5)$. The ten digits are the proposed common values in
zero-based slots 13 through 22. In the fleet use a quoted string
`light_meet` and `light_only: true`. The setting is optional and bound to
both the search signature and the journal. Keep the executable that wrote
a journal. The guide requires a build with this option. With the option
off, v11 retains its existing search signature and journal header.

The [distance tables](../engine/light_meet.hpp) use all light moves without
contact or length restrictions. In slot order $(13,14,16,17)$ the possible
nonzero moves are the four signed unit axes and the signed diagonal
$(1,1,1,1)$. For $(19,20,21,22)$ the diagonal is $(1,-1,1,-1)$.
Slots 15 and 18 each have unit steps. Each move changes at most one block.
In a four-dimensional block minimize over the five residues for the
diagonal, paying its Lee weight and the Lee weights of the remaining
coordinates. Here the Lee weight of $r$ in $0,1,2,3,4$ is $\min(r,5-r)$.
Adding the four block distances is exact in this projection.
The [core test](../tests/test_bbeam_core.cpp) checks the split on the 348
actual bricks and compares the tables with breadth-first search.

The direct projected distance is seven in both cases and can avoid
$T$ entirely. The suggested detours have distances $6+7$ and $7+7$.
Reaching one of these values requires at least two exceptional turns on each arm. Indeed both
ends agree on slots $(14,16,17)$. Only the four exceptional types change
these three slots, by a signed unit vector or by $\pm(1,1,1)$.
Subtracting the common starting triple from the proposed one gives
$(-1,-2,-1)$ or $(1,2,1)$, respectively. Neither is one allowed move.
Both are sums of two, a diagonal and a unit step. This argument also
applies after unfolding since $T$ is closed under $\theta$.
The ranking adds 32 times the distance to the chosen value, taking
the nearer of the two orientations under `--fold-conj`. The weight is a
heuristic to compensate for the cost of temporarily longer words.
These moves still need real contacts. The priority check for a literal
word meeting runs independently of the score.

Run `python3 -BO tests/j2_guide.py ./bbeam` to compare stock and guided
ranking at class three, one thread, width 96, 18 steps, unfolded. The
[experiment](../tests/j2_guide.py) reads its own fresh journals, counts
length-five and exceptional turns along retained paths, and recalculates
both frontier distances. Each pair below gives the two independent minima
over the retained frontiers including seeds. The final column counts
distinct common projected values across the two stored histories, which
also include children outside the next beam.

| Right input | Cap | Stock minima | Guided minima | Common values, stock / guided |
|---|---:|---:|---:|---:|
| $Y_1^5$ | 86 | 5, 6 | 3, 6 | 0 / 0 |
| $Y_1^5$ | 142 | 5, 6 | 0, 2 | 0 / 0 |
| $Y_1^5$ | 174 | 5, 6 | 0, 0 | 0 / 3 |
| $Y_2^{-5}$ | 86 | 5, 6 | 4, 6 | 0 / 0 |
| $Y_2^{-5}$ | 142 | 5, 4 | 1, 2 | 0 / 0 |
| $Y_2^{-5}$ | 174 | 5, 4 | 0, 0 | 0 / 2 |

These are local observations by codex-8e3d (#861). Tie order can vary
across builds. Each run at cap 174 visited 40,852 states. The stock
paths retained at most one exceptional occurrence per side there.
With guidance the maxima were 2 and 4 for the first comparison, 2 and 3
for the second. Different paths can attain these maxima.
`meet_front_a` and `meet_front_b` report the current retained minima.
Even two zeros leave the other coordinates and actual word equality
unchecked. **None of these twelve runs found a word meeting.**
The depth here is for comparing rankings only. The integer cost test
in [#872](https://github.com/agalatan/math-lean/issues/872) needs at
least 42 primitive light turns in total for either signed comparison,
with any conjugator. At 18 steps per arm these trials allow only 36.
For a proof search use at least 21 steps per arm with equal budgets.
This is necessary and gives no guarantee that a meeting exists.

At 24 layers per arm and cap 174, one shared ten-slot value on each
guided comparison survived the cutoff of 42 total turns. The unguided
searches again had none. No pair agreed on all 33 coordinates.
For each shared value the journal reader takes the last stored layer
on each side, so it tests the maximum total depth for that value.
Use `--steps 24 --caps 174` to repeat this comparison.

## Guiding all 23 light coordinates

Keep the ten slots above and prepend a proposal for slots 0–12.
All short turns preserve slots 23–32. Both inputs have the same values
there. For the two signs use these strings with `--light-meet`.

| Right input | Target for slots 0–22 | Minimum arm costs in this additive model |
|---|---|---|
| $Y_1^5$ | `10221411301002322011102` | 10 + 10 |
| $Y_2^{-5}$ | `00220440001403011211043` | 13 + 14 |

These choices minimize the total cost **with the last ten target digits
fixed** and with the primitive free roots of length at most five.
To see this use the four exceptional columns in the next section.
Choose their signed counts on each arm independently, paying their Lee
weights. In the remaining ten high slots pay the Lee cost of reaching the
prescribed target on each arm separately. In the 13 low slots pay the
Lee distance between the resulting arms. Each residual step is a signed
axis, so this sum is attainable in the additive model. Minimizing over
$625^2$ choices gives the lower bound for any common low target.
[The checker](../tests/j2_alignment.py) then verifies that the two particular
low targets in the table attain those totals with balanced arm lengths.

The ranking penalty is $64d+10l$, where $d$ is the ten-slot distance
and $l$ the Lee distance from the prescribed low target. The two quantities
use the same target orientation. Folding takes the lower penalty of
the target and its reflected image. A single mixed turn may affect both
parts. The penalty is a heuristic and gives no move-count bound.
For 23 digits `meet_front_a` and `meet_front_b` report the minimum
penalty on each retained frontier.

### Trial with room for word growth

Run from `research/burnside-compute` with a fresh trace path.

~~~sh
python3 -BO tests/j2_guide.py ./bbeam --steps 26 --beam 32 --caps 234 --full --trace /tmp/j2-paths.jsonl
python3 -B tests/j2_alignment.py
~~~

The three columns count distinct vectors common to both stored histories.
The last column counts only full vectors with a pair at total depth at
least 42. The trial uses class three, one thread and no folding.

| Input | Guide digits | Slots 13–22 | All 33 | All 33 at depth ≥42 |
|---|---:|---:|---:|---:|
| $Y_1^5$ | off | 0 | 0 | 0 |
| $Y_1^5$ | 10 | 5 | 0 | 0 |
| $Y_1^5$ | 23 | 1 | 37 | 13 |
| $Y_2^{-5}$ | off | 0 | 0 | 0 |
| $Y_2^{-5}$ | 10 | 1 | 0 | 0 |
| $Y_2^{-5}$ | 23 | 1 | 0 | 0 |

All 13 saved vectors have the prescribed ten high slots. Exactly one
equals the entire 23-slot target. The reader saves the last stored pair
per vector, including children outside the next frontier. Replaying a
pair verifies its turns and central alignment. The number of vectors
reached in a run also depends on the beam's selection.

All six searches ended without a word meeting. Each visited 54,740
states except the unguided second comparison, which visited 54,636.
These are local observations. Heap tie order can change the saved paths.
The second command checks the [13 saved pairs](../tests/j2_aligned.jsonl)
without rerunning the search. Each path is a list of zero-based rotations
and roots. Rotate the canonical word, prepend the inverse fifth power
and canonically reduce again. The checker verifies the contacts and length
cap and recomputes all 33 coordinates from the resulting words with the
independent [JavaScript collector](../../burnside-joint/code/Central.mjs).

### At least 15 additional fifth powers for each saved pair

For each of those 13 specific pairs $x,y$, any expression of
$x g y^{-1}g^{-1}$ as a product of conjugates of fifth powers with
cyclically reduced roots of length at most five needs at least 15 factors,
for **any** $g$. Here even proper powers are allowed. Each path pair
has already used at least 42 turns out of 52. This excludes every
continuation of those pairs within this budget. It says nothing about
other pairs, longer roots, or nonidentity in the ordinary group.

Use the [degree-four Magnus expansion](../../burnside-rank/Finiteness/Fox/Variable.md)
over $\mathbb F_5$, sending the generators to $1+X$ and $1+Y$.
In this truncated algebra $(1+u)^5=1$ for every element $u$ with
zero constant term. Record the signed multiplicity of each positive
generator edge along a word, subtracting reverse traversals over the
integers. Both endpoints are loops, checked directly. Free cancellation
preserves the chain. Consequently the chain of $x g y^{-1}g^{-1}$ is
$C_x-s C_y$ where $s$ is the image of $g$ and acts by left translation.
The two walks for the conjugating stem cancel. Likewise each conjugated
fifth contributes a translated loop of norm at most 25.

Compute the minimum of $\|C_x-s C_y\|_1$ without enumerating the group.
Edges based at $u$ and $v$ with the same label and sign can cancel only
at $s=uv^{-1}$. Credit that shift with the smaller absolute multiplicity.
Since each translation is a bijection the credits for a fixed shift
count exactly the overlap. Subtract twice the largest total credit from
the sum of the two norms. The 13 minima range from 351 to 371.
Fourteen factors can supply at most 350. The obstruction uses only
the replayed words and the truncated ring, independently of the model
used to choose the targets.

## Bridge costs for the earlier balanced search

[Balanced.md](../Balanced.md) records 71 pairs of paths reaching the same
ten coordinates. For the actual cyclic endpoints of each pair, count
the extra turns in a bridge up to conjugacy, in the free group.
Each turn may use an arbitrary conjugate of a fifth power with a cyclically
reduced root of length at most five that is not a proper power. No bounds
on conjugators, intermediate lengths or contacts enter this count.

| Saved pairs | Slots 0–22 alone | With affine test | Also allow proper powers | Also make single-generator fifths free |
|---|---:|---:|---:|---:|
| 35 from `full1` | 9–13 | 13–17 | 12–15 | 11–13 |
| 36 from `full2` | 13–16 | 14–19 | 14–18 | 13–16 |

Each range is the smallest through the largest value across the indicated
pairs. All four columns give lower bounds. There is no matching construction
of bridges here. The first two columns count exactly the root types used
in the light trie. The third allows the wider root convention of
`verify_cert.py --max-root-len 5`. The last works in $C_5*C_5$.

Run `python3 -B tests/j2_bridge_cost.py` with Node installed. This
[check](../tests/j2_bridge_cost.py) replays the traces and affine tests from
[the balanced search](../Balanced.md#why-another-four-cells-are-necessary-for-these-pairs).
Use the central extension and collector of
[Cut §2](../../burnside-star/rank/Cut.md), keeping slots 0 and 1 as well.
All endpoints and fifths map to the identity in the restricted quotient.
Their central coordinates add under multiplication and ignore conjugation.

Of the 348 candidate roots, rotation and inversion leave 41 classes.
Every class gives a signed unit vector in the first 23 coordinates except
`AABAb`, `AABaB`, `ABBAb` and `ABBaB`. Every unit axis occurs.
For each of the $5^4$ possible signed counts of the four exceptions modulo
five, subtract their contribution from the difference of the endpoint
vectors. Charge the Lee weights of those four counts and of the 23 residual
entries. The minimum over all choices is exact in this additive model
because one can realize each signed count separately there.

For the additional constraint, [the affine argument](../Balanced.md) requires
at least four factors from its eight visible types. A primitive free root
that shortens in the free product cannot yield a visible type of length five.
Among the four exceptions only `AABAb` and `ABBaB` are visible.
The remaining visible roots account for exactly the signed axes
14, 16, 17, 19, 20 and 22. For each choice of counts let $v$ be the
Lee charge on these two exceptions and six axes, and $u$ the rest of the
charge. Minimize $u+\max(4,v)$ over the same 625 choices. This counts
the four visible factors only to the extent they were missing from the
central cost. It never assumes an additive surcharge of four.

Proper powers of cyclic length at most five affect at most one axis
among slots 0–3. The four underlying roots of length one or two can all
be squared, so a nonzero residue there costs one occurrence. They are
invisible in the affine test. Passing to $C_5*C_5$ also discards slots
0 and 1 because these charge single-generator fifths. These changes
give the two rightmost columns. In particular with 13 primitive turns
remaining across the two free-group arms, no saved `full2` pair can be
joined. Another pair or a longer root needs its own analysis.
