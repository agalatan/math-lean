# Positive words and the finite residual

We write $B=B(2,5)$ and $R=R(2,5)$. A **positive exception** is a string in
$a,b$ equal to 1 in $R$ and unequal to 1 in $B$. Finding just one would
prove infinitude. No such string has been proved to exist. The short
[Romanian account](Findings.md) and [derivation](Etapa8.md) are preserved
alongside the English guide below.

## A decision test independent of the enumeration

~~~text
U = bbbaabbbababbbaabbbababbaaabbababb
V = ababbaaabbababbbaabbbababbbaa
t = aaabbbabababbbaaabbbabababbbbaabbbbababab
Z = bbbaabbbababbbaabbbababbaaabbababbaaabbbabababbbaaabbbabababbbbaabbbbababab
~~~

For elements $a,b$ of any group of exponent dividing five,

$$\langle a,b\rangle\text{ finite}\quad\Longleftrightarrow\quad U=V
\quad\Longleftrightarrow\quad Z=1.$$

1. Use [SecondFortyTwo.pair_iff](../../burnside-5/Burnside5/Core/SecondFortyTwo.lean)
   at $x=b^3a, y=b^2$. The new pair generates the same subgroup since
   $b=y^3$ and $a=b^{-3}x$. [Positive](Lean/Positive.lean) checks the
   spelling transformation and [Positive34](Lean/Positive34.lean)
   composes the theorems. This uses F₂, distinct from [J₂](../j2/README.md).
2. Rotate $Vt$ to a fifth power at its start and erase it, eleven times.
   The rotations and root lengths are [listed and proved](Formal/Single.lean).
   Cyclic rotation preserves triviality by conjugacy. Thus $Vt=1$ and
   $Z=Ut=UV^{-1}$ in every such group. The strings $Z$ and $UV^{-1}$
   differ as words in the ordinary free group. Their fifth-power lengths
   need separate arguments.
3. On the free generators, `Burnside5.Burnside.Positive.single_infinite`
   gives $B$ infinite iff $Z\ne1$. It follows that $Z$ dies in $R$.
   See [the axioms](Axioms.md) for inherited native computations.

[The finite fibre](Checks/README.md) contains exactly 33 spellings of $U$
through length 34 in $R$. These are $U,V$ and 31 distinct insertions of
$a^5$ or $b^5$ in $V$. If $B$ is infinite, only $U$ represents its element
through length 34 in $B$. Otherwise all 33 do, and its minimum length is
29. [Geodesic34](Lean/Geodesic34.lean) states the isolation hypothesis.
Likewise $t$ is the only positive inverse of $V$ through length 41 in $R$
by [the suffix check](Checks55/Suffix.cpp). The proof of $Vt=1$ transfers
this uniqueness to $B$.

## What happens at length 60

Use the [catalogue](../shlepkin/Shlepkin-89.csv), row **1**. Write $L,R_0$
for its two sides, and use $P,Q$ below only for the two 60-letter strings.

~~~text
L  = abbabaababbaabababbaababbabaab
R₀ = bababaabbaabbababaabbaabbababa
T  = abbaabbababaabbaabbababaabbaab
D  = bababaabbaab
P  = aabababbaabbaabababbaabbabaababbabaabbababaabbabaababbabaabb
Q  = aabababbaababbabaababbaabbababaabbaabbababaabbaababbabaababb
~~~

Write $\rho_i$ for left rotation and $\sigma$ for exchange of $a,b$.
The literal equalities

$$\rho_{49}(Q)=LT=\sigma(\rho_{25}(P)),\qquad R_0T=D^5$$

give $Q=1$ iff $L=R_0$. For $P$ exchange the generators. This is
[AtSixty.both](Formal/Sixty.lean). Exchange is an automorphism of $B$.

The [enumeration](Checks55/Through60.md) relies on HWW collection in $R$.
It uses 5,548 of the 5,764 [verified shortenings](Checks/cut.txt), excluding
[216 left sides](Checks55/omitted.txt). Each shortening is an equality
in $B$. Applying one on a circle preserves triviality and drops the
length. For the other circles, match half-words, test all coordinates
and retain the least rotation. Length must be divisible by five by
abelianization.

| Length | Representatives left by this dictionary | Further identities verified | Unresolved |
|---|---:|---:|---:|
| 1–44 | 0 | 0 | 0 |
| 45 | 26 | 26 | 0 |
| 50 | 64 | 64 | 0 |
| 55 | 132 | 132 | 0 |
| 60 | 188 | 186 | 2 |

The files [through 55](Checks55/Through55.rows) and [at 60](Checks55/Beyond.rows)
give each word with its six coordinates. [Ball60](Formal/Ball60.lean)
proves the induction. [Orbit60](Formal/Orbit60.lean) gives the exact
classification with external scan and hit hypotheses. The two orbits
are disjoint and each has size 60. Hence there are **zero or 120**
exceptions through 60. The latter case is equivalent to failure of row 1.
The quantifier here is over words compared with the identity. General
equalities between two short positive words require a separate calculation.

Consequently, **if $B$ is infinite, its shortest positive exception has
length 60, 65, 70 or 75**. Proving row 1 would remove just the first option
by this argument. [Checking segments](Checks55/Pairs.cpp) singles out its
length-30 sides up to symmetries. [Reversal](Checks55/Reversal.md) gives
an order-$5^{21}$ obstruction to dropping the conjugacy of $ab,ba$
when trying to deduce a stronger test.

## Three different ways of bounding a proof

* **Limit intermediate lengths.** [Frontier.Stage](Lean/Frontier.lean)
  is an equivalence on positive words with cancellation and insertion
  of the same end letter within the cap and every fifth power fitting
  the cap equated to the empty word. Equality is forced if it holds in
  every such relation. Taking the union over caps recovers equality in
  $B$. Two [20-dimensional matrices](Lean/Separate.lean) separate $U,V$
  through cap 44. [The remaining stages](Lean/Boundary.lean) reduce
  infinitude to **every** cap $n\ge45$ still admitting separation.
  See [the first boundary](Checks55/Boundary45.md) and
  [how the matrices were obtained](Checks/Jet/README.md).
* **Limit the roots.** Write $G_d$ for the group imposing only fifth
  powers of positive roots through length $d$, globally, allowing arbitrary
  conjugators. $G_8$ has largest nilpotent quotient of order $5^{40}$.
  [At nine](Finite9/README.md) this quotient is already $R$. A finite
  solvable image of $G_9$ separating the pair must have order at least
  $5^9\cdot11^{125}$. Neither a finite quotient separating at one stage nor
  failure to find one decides persistence at all later stages.
* **Count factors in the ordinary free group.** For $UV^{-1}$ the
  [unrestricted lower bound](Positive9/Arbitrary/README.md) is 12.
  With positive roots through eight no expression exists. With positive
  roots through nine the [lower bound is 21](Second/README.md), allowing
  inverses and arbitrary conjugation. There is no matching upper bound
  here. [Six.four](Formal/Four.lean) needs four of ten directions on
  the explicit list. [Catalogue.py](Formal/Catalogue.py) checks coverage
  of all 1,022 positive roots by 127 primitive rotation classes, 24
  with nonzero labels. The six coordinates and the coverage calculation
  are described [here](Checks55/Four.md).

For the last exclusion, the [first layer](Positive9/README.md) leaves
one signed multiset at 19 and thirteen at 20. The [second extension](Second/Check91.md)
has 91 generators. An [independent algorithm](Second/Audit/Audit.md)
checks 130,039 overlaps and accounts for zero and opposite lifts.
Among 1,828 choices, 32 pass the integral test. Each fails after allowing
all conjugation displacements. This is a finite computation with a
paper reduction, outside Lean.

For unrestricted roots, [the uniform bound](Width/Width.md) of 2,689
in all integral nilpotent quotients prevents a divergent-width argument
for **any** word killed by $R$, including J₂, if its stated inputs hold.
Coherent roots in a completion need not be words in the free group.
[Fixed dictionaries](Width/Thin.md) have a separate conditional analysis.

## Other possible routes

* [The weighted growth criterion](Ponderi.md) uses [minimal spellings](Checks/README.md)
  through length 27. The finite automaton checks a potential. A bound on
  all later minimal shortenings is still needed for
  [Frontier.infinite_of_tail](Lean/Criterion.lean).
* [Five-point colours](Lean/Color.md) would supply a transitive action.
  A finite palette and unrestricted extension of partial automorphisms
  each encounter explicit obstructions.
* [Integral group-ring units](Lean/IntegralWalk.md) give necessary
  consequences in nontrivial images of the residual. These statements
  leave existence of such an image open.

## Reproduction

From this directory use Python 3.10+, Node 20+, Bash, and a C++17
compiler with 128-bit integer support. Keep assertions enabled.
Run individual commands according to the result to be checked.
The large enumerations need substantial time and memory.

~~~sh
python3 -B ../verify.py
bash Checks/replay.sh
FULL=1 LOCAL25=1 bash Checks/replay.sh
bash Checks55/Replay.sh
bash Width/replay.sh
bash Positive9/Replay.sh
bash Positive9/Arbitrary/Replay.sh
bash Second/Replay.sh
FULL=1 bash Second/Replay.sh
bash Finite9/replay.sh
~~~

`SKIP60=1` skips the largest half-word run in Checks55. The default
Second replay checks the stored multisets, and `FULL=1` regenerates
them by both searches. The `.rows` files are inputs to the smaller
replays. The `.expected` files record reference results. Only explicit
comparisons in the scripts are automated.

Prepare [Burnside5](../../burnside-5/README.md) with its pinned Lean
toolchain before the following commands. [verify_lean.py](verify_lean.py)
uses Lake for dependencies and a fresh directory for local modules.

~~~sh
python3 -B verify_lean.py
python3 -B verify_lean.py Boundary Criterion
python3 -B verify_lean.py --all
~~~

The default targets are Single and Orbit60. The full run includes the
expensive native matrix tests. In a prepared environment `--env` uses
the existing `LEAN_PATH`. Each module compiles separately. Thin and
Single share declaration names and must not be imported together.
See [the module guide](Formal/README.md) and [axioms](Axioms.md).
