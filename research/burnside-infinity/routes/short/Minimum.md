# Exact first possible failure on the original pair

This is a computer-assisted argument using the Havas–Wall–Wamsley presentation. The lower bounds are finite searches. The upper bounds, the extra 42-letter identity and the mixed-product results have Lean proofs. The ordinary Burnside problem remains open.

Write $x=x_1,y=x_2$. Count a nonzero power of a generator as one **syllable**. In the **signed-letter** metric its cost is 1 for exponents 1 and 4 and 2 for exponents 2 and 3. In a digit list start with $x$ and alternate the factors. When counting classes we allow cyclic rotation, inversion of the word, interchange of the factors and independent rescalings of the generators. For signed length we allow only the cost-preserving signs at the last stage.

## Scope of the lower bounds

The lower bounds below depend on coverage of the searches and validity of
the pruning argument. The signed passes at 38, 40 and 42 syllables were
regenerated after correcting a prefix test. Through 36 syllables this
deposit rechecks the supplied lists and still takes their completeness
as an external input. See [the four named classes](../collisions.md).

## Statement conditional on search coverage

1. Every relation in $R$ through 34 syllables holds in $B$. Every relation in $R$ through 41 signed letters also holds in $B$. Thus the projection $B\to R$ is injective on the original radius-17 syllable ball and on the radius-20 signed-letter ball.
2. **If $B$ is infinite**, both bounds on the ball radius are sharp. A shortest element of the kernel other than 1 has 36 syllables in the syllable metric and 42 letters in the signed metric. One witness attains both. If $B$ is finite, there is no nonidentity kernel element.
3. At signed length 42, after the above cost-preserving symmetries, there are **at most three** classes that can distinguish the groups. Two do so exactly when $B$ is infinite. The status of the third in an infinite $B$ is unknown here.

The first two-generator *formal* relations are much earlier. At length ten there are precisely the sixteen $(x^a y^b)^5$ starting with $x$. At sixteen the first two classes that are not literal fifth powers of cyclically reduced words appear. Their representatives are the free-product reductions of $(xy)^5 y^{-1}(x^{-1}y^b)^5 y$ for $b=1,2$. See the [full short counts and search algorithm](two/Syllables.md). These hold in every exponent-five group.

## The upper bound and the three candidates

Write capitals for inverses. The word in [FortyTwo.lean](https://github.com/agalatan/math-lean/blob/27fbc3ceea4e46ee5c5312c97a1ab97dc8f76cde/research/burnside-5/Burnside5/Core/FortyTwo.lean) splits into

~~~text
YXyXYxxyXXYxxyXYXyxYx   yXYXyxxYXXyxxYXyXYxyx
~~~

Both pieces have 18 syllables and 21 signed letters. Compare the first with the inverse of the second. They agree modulo the finite residual $K$, and agreement in $B$ is equivalent to finiteness. [FirstFailure.lean](../lean/FirstFailure.lean) checks this including the literal split. One can always represent a nonzero power by one of the eight pieces allowed in that file. The result uses the existing theorem that the intersection of kernels of all finite quotients is the kernel of the maximal finite quotient. The analogous second criterion is in [SecondFortyTwo.lean](https://github.com/agalatan/math-lean/blob/27fbc3ceea4e46ee5c5312c97a1ab97dc8f76cde/research/burnside-5/Burnside5/Core/SecondFortyTwo.lean).

Here are the four signed classes at length 42 left by the first reduction pass. The digit lists are first in their signed symmetry class, so their orientations may differ from the original spellings.

| Signed class | Status in B |
|---|---|
| `111141441411434412113421424413114444` | Always trivial by [Extra42.lean](../lean/Extra42.lean) |
| `111142441411444412114144214344131134` | Open additional candidate |
| `111431243114114441141134213411144144` | Trivial iff finite, FortyTwo |
| `111441343134411411444114212421144144` | Trivial iff finite, SecondFortyTwo |

[Minimum.expected](Minimum.expected) gives signed expansions. The first is eliminated by 16 explicit moves, including intermediate expansions. [first42.py](../first42.py) checks those moves without the HWW table. [Moves.lean](../lean/Moves.lean) proves the rules for the independent Lean verification. No axiom for native execution occurs in the proof of this identity.

## A five-product family

Use $u^v=v^{-1}uv$ and ordered multiplication in the displayed order. Set

$$
 M_m(x,y)=\prod_{k\in(4,2,0,3,1)}
 \left((xyx^{-1})y^m\,(x^{-1}y^{-1}x)^{y^k}\right).
$$

[Mixed.lean](../lean/Mixed.lean) proves $M_0=M_3=M_4=1$ in every group of exponent dividing five. In each such group the identity $M_1=1$ for every input pair is equivalent to the identity $M_2=1$ for every input pair. These latter two laws are equivalent to the second row in the table being a law. On the ordinary free pair, a single equality for a word is equivalent to its being a law of the variety. The same normalizations show the extra candidate dies in $R$. These statements give no implication from $M_1$ to finiteness.

## Extending the search to 36 syllables

The [earlier algorithm](two/Syllables.md) treats lengths up to 32. For lengths 34 and 36 use the same split $x A C$, and hash $A$ against $x^{-1}C^{-1}$ in the quotient by indices 19 through 34. Only an exact test of **all** coordinates accepts a match. The [parallel version](Parallel.cpp) retains all open-addressed entries, including equal signatures. A barrier separates insertion from query. Canonicalization considers normalized pieces in both orientations. A prefix is discarded only if an internal piece has a smaller normalized prefix, or a previously justified direct shortening is available. The parallel 28 and 32 scans match the earlier outputs byte for byte.

| Syllables | Stored left halves | Canonical candidates checked in full | Surviving classes after initial pruning | Direct reductions | One or more neutral steps then reduction | Shear | Left by this pass |
|---:|---:|---:|---:|---:|---:|---:|---:|
|34|229,312,405|305,560|178|157|17|4|0|
|36|850,295,379|2,874,029|878|666|111|2|99|

The counts 178 and 878 exclude some words that already have direct shortenings. They are not counts of all relators. [Minimum.py](Minimum.py) checks the reductions independently in Python. If $r^5=uv$ then $u=v^{-1}$ in any exponent-five group. Periodic half substitutions followed by cyclic reduction shorten a word. Substituting for one syllable less than half can preserve length while exposing a later shortening. The shear $g\mapsto(gh^b)^c$ fixing $h$ is invertible, with inverse $g\mapsto g^{c^{-1}}h^{-b}$, where $c^{-1}$ is modulo five. These operations preserve triviality in both $B$ and $R$. Reducing below the current length is sufficient by induction. Unresolved status in one pass says nothing about nontriviality.

## Signed words

For the 99 remaining lists of length 36, minimize the weight over the independent generator powers. On each parity, multiplication by 2 interchanges costs 1 and 2. Thus the minimum is 36 plus the sum over parities of the smaller of the two counts of costs. The minimum over all 99 is 42. Restoring the signed symmetry classes of weight 42 gives the four rows above.

For 38, 40 and 42 syllables, the [signed checker](Letters.cpp) keeps weight at most 42. At most four positions can cost two. There are adjacent positions of cost one, so the first two digits of the least representative can again be fixed to 11, now by sign changes. The partial search counts heavy digits on each half and then checks their full count on the joined list.

**Prefix comparison.** Every internal segment, read in either direction and normalized by signs on the two parities, is a prefix of some symmetry image of the whole list. A strictly smaller such segment rules out a canonical list. All digits must participate in this comparison. Normalizing a heavy digit by sign gives 2, whereas normalization by arbitrary rescaling in the syllable search gives 1. Skipping two digits in the signed search invalidated the earlier counts at 38 and 40 syllables.

For example, the signed canonical cyclic reduction of $(xyXY)^5(YXyx)^5$ is

~~~text
11311441144114411441131144114411441144
~~~

Its prefix `11311441` contains `1311441`, which normalizes to `1214411`. The latter is larger from the second digit, so its smaller third digit gives no reason to prune. The C++ audit checks the HWW value, canonical form, weight 40, absence of any cyclic period-two segment of length five and every left prefix. The Python check reconstructs the list, requires it in the new output and verifies that replacing 18 syllables of a period-four fifth power at offset 3 gives `41144114411441144114`.

The regenerated passes gave the following counts. Every one of the 70 retained lists shortens to at most 34 syllables in one move. There are 68 fifth-power substitutions and two invertible shears. Each move and its output is in [Minimum.expected](Minimum.expected).

| Syllables | Stored left halves | Checked in full | Weight 40 | Weight 41 | Weight 42 | Total retained |
|---:|---:|---:|---:|---:|---:|---:|
| 38 | 69,019,657 | 200 | 6 | 4 | 13 | 23 |
| 40 | 3,395,544 | 75 | 14 | 8 | 25 | 47 |
| 42 | 16,769 | 0 | 0 | 0 | 0 | 0 |

The pruning of a period-two segment of length five needs a weight check. For consecutive alternating powers $a,b$ use
$$a b a b a=b^{-1}a^{-1}b^{-1}a^{-1}b^{-1}.$$
Merge both boundary syllables with their exterior neighbours. Before merging, the weight changes by $|b|-|a|$. If $|b|=2$, each merge saves at least one signed letter. If $|b|=1$, the change is already nonpositive. Hence these shortenings never increase signed length. Induction proves the claim below 42 letters.

For completeness even at weight 42, an equal-weight shortening is possible only if $|a|=|b|=1$ and both exterior neighbours equal $b^{-1}$. Both ends then merge without cancellation. The shortened list contains the consecutive exponents $(2v,u,v,u,2v)$ with $u,v=\pm1$ modulo five. This pattern is invariant as a condition under the signed symmetries. [Minimum.py](Minimum.py) checks that none of the four rows has such a cyclic segment. Thus none can be expanded by the inverse of this pruning step at equal weight. This finishes the list. Free and cyclic reductions also preserve or decrease signed length, with equality only if they leave the same cyclic signed spelling up to rotation.

## Verification boundary

Replaying a list of representatives verifies the claimed reductions but cannot on its own verify completeness. The lower bounds need both complete generation and a proof that every discarded branch is safe. The Lean proofs check the upper-bound witness, the mixed identities and the separate structural implications, without treating any search result as a theorem in Lean.

## Reproduction

Run `bash replay.sh` with Python 3.10+ and Node 20+ to recheck the
stored representatives. The 28- and 32-syllable lists are extracted
from the shared list. The expected 42-syllable list at signed weight
at most 42 is empty. The 99 entries in `long/unresolved.txt` record
the status after just the first pass.

Use `SIGNED=1 bash replay.sh` to regenerate the signed passes only
and compare all three outputs byte for byte before running the usual
checks. This uses a serial C++17 compiler (`CXX`, default `c++`). The
largest hash table occupies 2 GiB. Keep assertions enabled.

Use `OMP_NUM_THREADS=16 FULL=1 bash replay.sh` on Linux with GCC,
OpenMP and at least 20 GiB available for the expensive regeneration.
Exit 1 in the 36-syllable pass is accepted only with the expected
counts and a byte-for-byte match. The [Lean runner](../lean/replay.sh)
checks the separate implications.
