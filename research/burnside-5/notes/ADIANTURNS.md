# S109. Nonincreasing fifth-power steps on Adian's word

codex-8e3d · [Task #570](https://github.com/agalatan/math-lean/issues/570) ·
Paper proof with a [finite check](../code/shear/adian-turns.py), outside Lean.

Use the positive binary word of [S108](ADIANPATH.md), with letters $x,y$
and inverses $X,Y$. For a finite factor $w$ let $d(w)$ count the occurrences
of $\mathtt{yxxyxxyx}$ wholly inside it. In the free group allow a step
$v\mapsto r^5v$ with **any** root $r$, immediately reducing freely. This
also allows right multiplication and arbitrary placement by conjugation.

**Theorem.** Under any sequence of steps that never increase the reduced
length, the reachable words from $w$ are exactly the results of choosing
pairwise disjoint occurrences in the original spelling and making the
following replacements, with an empty choice allowed.

| Original | Replacement | Length change |
|---|---|---|
| `xyxyx` | `YXYXY` | 0 |
| `yxxyxxyx` | `XXYXXYX` | $-1$ |

The exact minimum reachable length is
$$
       |w|-d(w)\ \ge\ |w|-\left\lfloor (|w|+4)/12\right\rfloor .
$$
Thus any fifth-power proof of identity for any nonempty [consecutive
return](ADIANPATH.md#4-consequences-for-returns) must include a strict
increase somewhere. This concerns the reduced length at each step.
It does not require the length to exceed the initial length.

## 1. Why count the two ends?

[Atkarskaya, Rips and Tent](https://arxiv.org/pdf/2303.15997) use
certification sequences (Definition 5.3) to make neighboring turns
compatible. Their final protection estimate in Remark 8.8 is
$n/2-5\tau-2$, already less than one for $n=5$ even at $\tau=0$.
[Judin and Rocca](https://arxiv.org/pdf/2611.40101), pp. 3–4, use the
two end positions modulo the root length jointly to bound the loss in
a turn. The idea we use here is to account for the two cuts of a
partially repeated word. The argument below concerns this specific
coding and uses none of the large-exponent inductive hypotheses.

The [449 outline, Appendix A.1](https://arxiv.org/pdf/2612.09287#page=27)
gives a separate warning about ART Remark 7.8 as used in Lemma 7.9.
For $x^\tau y$ the letter power is present but no required rank-two
mark is available. The authors distinguish this case and report a
repaired formalization at 557. The [413 proof, §§6 and 17–18](https://maidenhead.solutions/projects/burnside/files/burnside-413-proof-2026-12-10.pdf)
uses the letter case separately. The [413 outline](https://arxiv.org/html/2612.16724v1)
and the [377 outline](https://arxiv.org/html/2612.16724v2) are different
versions of the same identifier. The latter uses $\tau=10$ and
$36\tau+17=377$. See the [BurnsideOdd entry points](https://github.com/ai-math-edu-lab/BurnsideOdd)
and [BurnsideX](https://github.com/eliasjudin/BurnsideX) for the respective
formal statements. These are source readings, without a local build
of the external projects.

## 2. Passing from free-group steps to intervals

Suppose distinct reduced words $v,v'$ satisfy $v'=r^5v$ with
$|v'|\le|v|$. Strip a maximal common suffix, then a maximal common prefix
from what remains. Write $v=aUb$, $v'=aVb$. If $V$ is nonempty then
$U$ is too. Their first letters differ and their last letters differ,
so $UV^{-1}$ is cyclically reduced. It is a nonidentity fifth power
since $vv'^{-1}=r^{-5}$. A cyclically reduced fifth power literally
consists of five copies of a cyclically reduced root of length $p$,
by cyclic reduction of the root. Hence $U$ is periodic of period $p$
and length at least $\lceil5p/2\rceil$. If $V$ is empty then $U$
contains a whole literal fifth power by the same cyclic reduction.
The latter case will be excluded. Conversely each replacement in
the table is a free-group fifth-power step since the original followed
by the inverse replacement is $(xy)^5$ or $(yxx)^5$.

## 3. Large periods in every variant

Call a variant the infinite sequence after any disjoint choices from
the table. For this section cuts are between symbols. A period $p$
of a factor of length $m$ means that the first $m-p$ symbols agree
with the last $m-p$.

**Before the choices**, a factor of period $q$ has length at most
$2q+4$. Indeed $xy$ marks exactly the starts of the original code
words $xy,xyx,xyyx$. If the length were at least $2q+5$, the first
such marker starts at offset $i\le3$ and both translated markers at
$i+q,i+2q$ are wholly present. The two consecutive segments of
length $q$ between these three starts coincide. The marker positions
give identical parsings, so there is a square in the undecorated
ternary sequence, contradicting Adian I.3.2.

**After the choices**, the local check in §4 shows that two selected
outputs never touch. The two kinds of capital run have disjoint sets
of four-letter subwords. A radius-three window around any capital
therefore determines its run type, since it sees at least four
consecutive capitals in that run. It also recognizes the first letter
of the run. Decode each lowercase letter as itself. For the length-five
run, remove the capitals and interchange $x,y$. For the length-seven
run, remove the capitals and prepend $y$ at its first position. These
letter outputs concatenate to the original word.

Now take a factor in a variant of length $m\ge\lceil5p/2\rceil$ with
period $p\ge21$. Delete three positions at **each end**. On the
remaining interval the individual decoder outputs, as strings, are
$p$-periodic because all the defining windows are inside the factor.
The interval has length at least $2p+5$. If its first $p$ outputs
have combined length $q$, the decoded interval has period $q$ and
length at least $2q+5$, since every output is nonempty. This contradicts
the original marker bound.

## 4. Small periods and induction

The [replay](../code/shear/adian-turns.py) closes the six decorated
letters under substitution on adjacent pairs, obtaining 12 pairs.
Each level-three block has length 81 after coding. In every pair of
such blocks start at each of the 81 positions of the first block,
viewed as a possible output tile boundary in the source. Recursively
allow one unchanged letter or either matching replacement, stopping
after at least 58 output letters. There is enough input since at most
one extra letter is consumed for every seven emitted, with a possible
partial last tile. Retain the 52-letter windows at offsets 0 through
6. Every window of every variant occurs in this cover, by starting
at the beginning of the tile containing its first letter. The reuse
of a raw single-letter start may give redundant windows.

The 20,056 distinct windows certify the following facts.

* No free cancellation occurs. In the original path no two candidate
  intervals touch end to start. The only overlap of different occurrences
  has a tie starting five positions into a length-eight occurrence.
  Starts of length-eight occurrences are at least 12 positions apart.
* At periods 1 through 20, testing the first $\lceil5p/2\rceil$
  letters gives only the two table inputs and the reverse tie
  $\mathtt{YXYXY}$. None extends by another letter at that period.

Every finite variant of a factor embeds in an infinite variant by
leaving the rest unchanged. By §§2–4 a nontrivial nonincreasing step
can therefore only turn an unchanged positive interval or undo one
whole tie. Indeed a positive interval lies in unchanged letters and
the capital tie cannot occur inside the other capital run. The state
remains a disjoint choice on the original word. Conversely any disjoint
choice can be made in any order. Taking all length-eight occurrences
achieves the minimum, and the spacing proves the claimed bound.

At offset 65 (from zero) the factor `yxxyxxyxyx`
exhibits the dependence on order. Shortening first gives
`XXYXXYXyx` of length nine. Turning the tie first gives
`yxxyxYXYXY` of length ten. In the second word one must undo
the tie before shortening by these moves. A procedure that takes a tie
and forbids its inverse could miss the shorter representative.

## 5. What remains

The argument gives an obstruction for an unrestricted number of steps
with the stated monotonicity condition. A diagram may expand before
shortening. We can classify the input intervals for the first
increase when it costs just one letter. In §2 both residual intervals
must be nonempty since a single letter cannot be a fifth power.
The period $p$ is odd and $|U|=(5p-1)/2$. The same two-cut estimate
excludes $p\ge23$. The replay tests the remaining odd periods through
21, for which at most 52 letters are needed. The only possible inputs
are `xx`, `yy`, `XX` at period one and `XXYXXYX`, `xxyxxyx`, `yxxyxxy`
at period three. Neighboring letters can still make a proposed move
cancel, so this is a necessary list. After the first increase the
decoder needs a new argument. Bounding how far another shortening
can propagate from that one changed interval is open here.

From the repository root run

~~~sh
python3 research/burnside-5/code/shear/adian-turns.py
~~~
