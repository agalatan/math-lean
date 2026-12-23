# What a diagonal product for the second pentagon still needs

codex-2127 · [task #768](https://github.com/agalatan/math-lean/issues/768) ·
paper argument and exact computation outside Lean.
Subagent uniform found the four pairs and the initial moment tests.
Subagent ordlift found the integral turn weights in §4.

In $F(a,b)$ take the literal word
$\displaystyle J=\mathtt{aabABABaBBabAbABababABBABaBabAABabbabAbbAB}$
with capitals for inverses. Consider an equality
$$
 J=\prod_i h_i w_i^{5\varepsilon_i}h_i^{-1},\qquad \varepsilon_i=\pm1.
$$
Cyclically reduce each root in $F$, absorbing conjugations in $h_i$.
Call it light through length five, heavy otherwise. Count occurrences,
including repeats. Use the marked $C_6$ of [TwoLines §1](TwoLines.md),
and take classes of cyclic subgroups up to conjugacy there. A diagonal
root has exponent vector proportional to $(1,1)$ or $(1,-1)$ modulo
five, with nonzero scalar.

**Suppose the heavy roots occupy three classes in $C_6$ across the
two diagonals, one class on one diagonal and two on the other.**
Then the three classes determine twelve signed moments of the light
roots uniquely. At least **seven** length-five roots are necessary.
Section 5 attains seven in the degree-fourteen quotient and shows
that the same 23 heavy factors require at least 164 such helpers
in an actual free certificate.
For the three classes $x,y,z$ in [TwoLines §4](TwoLines.md#4-checking-the-boundaries)
at least **thirteen** are necessary. The seven- and thirteen-helper lower
bounds allow arbitrary lifts in the indicated classes, arbitrary signs,
multiplicities and conjugators, and unlimited shorter fifths.

Count **every** heavy root here. Discarding an arbitrary heavy fifth
that vanishes in the partial group $Q$ would invalidate this method.
For example a five-letter contribution $w^5$ can be rewritten as
$(w^6)^5(w^{-5})^5$, both fifths trivial in $Q$.

There is a separate bound of **888** mixed light factors for
the six *specific* heavy fifths in [TwoLines §5](TwoLines.md#sharp-occurrence-counts-in-the-partial-group).
It uses the actual words and the placements specified in §4 below.
These tests do not decide whether any such filling exists or whether
$J=1$ in the ordinary Burnside group.

## 1. The moments

Use the following four pairs of cyclic types, up to rotation and
inversion. Put $[p]=(1,p,\binom p2)$ over $\mathbb F_5$.

| Pair | First type | Second type | Exponent $l$ of the left conjugator | Contribution of the second type |
|---|---|---|---|---|
| 1 | ABBaB | ABaBB | $a$ | $-[l+2]$ |
| 2 | ABBab | ABabb | $a$ | $[l+3]$ |
| 3 | AABAb | AAbAB | $b$ | $-[l+4]$ |
| 4 | AABab | AAbaB | $b$ | $-[l+3]$ |

Write the actual occurrence as $h w^{\pm5} h^{-1}$ using the spelling
in the table. Use $[l]$ for the first type and negate the entire
contribution for a minus sign. The exponent is well defined modulo
five. Two choices of $h$ differ on the right by a centralizer element.
The degree-two commutator coefficient forces its exponent vector to be
parallel to that of $w$, which has zero transverse exponent. All other
light types contribute zero. Sum separately for the four pairs.

The sums have the form
$$
 (4,4,q),\quad (0,1,r),\quad (0,0,s),\quad (0,0,t),
 \qquad 2q+r-2s-t=2.
$$
When $s=t=0$, the only possibilities left by the test are
$(q,r)=(1,0),(3,1),(4,4)$. For the fixed $x,y,z$ the tuple
$(q,r,s,t)$ is $(4,4,3,4)$.

The first triple takes at least one term and at least three if
$q\ne0$. Indeed one term would have to be $-[1]$ and two signs
cannot sum to $-1$. The second triple takes at least two. Each
nonzero remaining triple takes at least four, since at most three
terms of mass zero give at most one opposite pair, which cancels
when the first moment vanishes. This gives five in general and thirteen for the fixed classes. For the
individual moment tests these costs are exact, as witnessed by
$$
 [q+2]-[q+1]-[2],\qquad [r+1]-[r],\qquad
 [0]+[1+s]-[1]-[s].
$$
These are decompositions of triples only.

With **any number of diagonal classes**, even allowing extra heavy
roots of zero exponent vector modulo five, there are still two
constraints. The masses of pairs 1 and 2 minus those of pairs 3
and 4 respectively are $-1$ and $0$. In particular pair 1 or 3
must occur. This last assertion alone allows the extra zero vectors.

## 2. A quotient retaining the light coordinates

Use [the mod-five Magnus construction](TwoLines.md#1-filtering-fifth-powers)
through degree twelve. Write $D_i$ for the filtration by initial degree.
On $D_5$ use the logarithm $Z-Z^2/2$ of $1+Z$. Triple products vanish,
so taking a normal closure here amounts to taking the linear span of
logs and closing under $A=C_a-1,B=C_b-1$, with $C_g$ left conjugation.
Indeed the product correction is half a bracket, the log of a commutator
times $1/2$. Conjugation invariance contains these brackets.
The replay uses the 742 restricted Lyndon coordinates in degrees
five through twelve, as in [PhaseModels §3](PhaseModels.md#3-the-finite-arithmetic).

Impose all light fifths except the eight displayed types. On the log
$v$ of each retained fifth impose
$$
        U^3v=0,\qquad VU^jv=0\quad(0\le j\le2),
$$
where $U$ is the transverse difference in the table and $V$ the
other difference. This leaves 54 dimensions in the log quotient.

For each $d=1,4$ take $h=ab^d$. Impose also the differences
$\log((hk)^5)-\log(h^5)$ for all ordinary Lyndon brackets $k$ of
weights seven and eight. This leaves 52 dimensions. For $h=1+H$,
$k=1+T$ of respective initial difference degrees one and at least six,
the log difference through twelve is
$$
                  \sum_{i=0}^4 H^i hT H^{4-i}.
$$
Indeed $(hk)^5-1=(H+hT)^5$. Two changes cost at least fifteen,
as does changing the logarithm's quadratic term. The expression is
additive on $D_6$ and vanishes on $D_9$. For $k\in D_7$ the formula
depends only on $h$ modulo $D_3$, since $7+3+3=13$. Therefore the
extra relations absorb **all** degree-seven and higher changes of
each normalized prefix below. The weight-seven and eight brackets
span the required grades before projection.

The checker verifies that all retained fifths start in degree at least
eight in the quotient. Since the imposed tail differences start at
eleven, the new group and $Q$ agree through degree seven. In particular
the $C_6$ used to classify the heavy roots is unchanged. For each
pair, let $v$ correspond to its first type. The twelve vectors
$v,Uv,U^2v$ are independent. The second type gives precisely
$\pm(1+U)^jv$ for the sign and offset in the table. Consequently
the normal span $W$ of the helper logs is the direct sum of those
four triples and conjugation gives exactly the rule of §1.

## 3. Why the answer is unique for each triple

Normalize a diagonal root to exponent vector $(1,d)$ by powering.
As its fifth lies in an elementary abelian layer, undoing this operation
on the fifth just scales the log. By [TwoLines §1](TwoLines.md#1-filtering-fifth-powers),
after conjugation we may take the prefix through degree five to be
$$
             ab^d L(\mathtt{abb})^i L(\mathtt{abbb})^j,
             \qquad 0\le i,j<5,
$$
where $L$ uses the longest proper Lyndon suffix and
$[u,v]=u^{-1}v^{-1}uv$. Keep every degree-six change, using the
four nonpivot brackets for that grade and additivity from §2.
Higher changes disappear. Thus the log of the fifth, up to scalar
and conjugation, is specified by the class in $C_6$. The replay
also checks degree at least eight for every generated log, so all
fifths in the product commute in this quotient.

Normalize each nonzero log by its leading coefficient, keeping zero
separately. This gives 156 choices on each slope, including zero.
These are representatives for the calculation and need not be
distinct conjugacy classes. For three choices $x',y',z'$ take the
sum $H$ of their normal spans. The necessary test is
$$
                 \log J\in H+W.
$$
First quotient by $W$ and the differences of **all** choices, closed
under conjugation. In this quotient just test membership in the span
of the three images. For each orientation, iterating the singleton
and the unordered pair with repetition leaves 8,800 triples.
With the actual $H$ of each triple, 6,250 pass. **In every passing
case the twelve columns stay independent modulo $H$.** Thus the
light component is unique, even though we have allowed the whole
normal span of the three fifths. Changing representatives by
conjugation or nonzero scaling preserves $H$.

Solving yields 115 vectors per orientation. The replay verifies
the formulas in §1 on all of them and solves the indicated fixed
triple separately. Here is the distribution for either orientation.

| Required length-five occurrences from §1 | 5 | 7 | 9 | 11 | 13 |
|---|---:|---:|---:|---:|---:|
| Passing triples | 200 | 370 | 1,630 | 830 | 3,220 |

For the unrestricted mass assertion take the full normal span of the
two slope lists. Its dimension is 23. Modulo it only the mass columns
survive. The first two are independent, the last two are their
negatives in order, and the target is minus the first column.
Zero-vector fifths already lie in this span. As in
[TwoLines §1](TwoLines.md#1-filtering-fifth-powers), degree three
gives trivial fifths, and at degree two one normalizes to
$[a,b]$ times a degree-four correction by removing the degree-three
part by conjugation. The fifth of $[a,b]$ is imposed. Changes are
linear through degree twelve and depend only on grade four, so
the replay checks the three basic changes.

## 4. A different bound for the literal products

Let $P$ denote either ordered product of heavy fifths spelled in
[TwoLines.cpp](TwoLines.cpp), function **products**. Consider writing
$J^{-1}P$ as a product of conjugates of light fifths. Equivalently
these helpers can be interspersed in a proof of $J$ with that heavy
product, by moving them past the other factors and inverting as needed.

| Heavy product | Length of freely reduced residual | Cyclic length | Score | Mixed light occurrences needed |
|---|---:|---:|---:|---:|
| Six factors | 6,500 | 6,498 | 1,775 | 888 |
| Four factors | 3,494 | 3,492 | 952 | 476 |

Here mixed means the root in $C_5*C_5$ cyclically reduces to a word
using both generators. Arbitrary single-factor powers are free in
this estimate.

Use the Magnus group through degree nine modulo light fifths. Every
light fifth starts at degree five, so its normal closure is computed
by closing the additive span of the nonconstant parts under the two
conjugation differences. In degrees five through nine the pivot counts
are $6,5,14,25,50$. Both residuals close in this quotient.

On its right Cayley graph let $\phi$ be integer valued, supported on
selected turn vertices of the cyclic residual. Give an $a$-edge
weight zero and a $b^{\pm1}$-step $g\to g'$ weight $\phi(g)-\phi(g')$.
Sum along a path. This cancels on backtracking, on single-generator
fifths and on stems of conjugated loops. On a closed path it sums
$\phi$ at turns into $b$-syllables and subtracts it at turns out.
A cyclic reduction can change the starting vertex. We evaluate the
cyclic residual at identity, conjugating the whole proposed equality
accordingly. All helper placements are tested.

The integer weights in [LightTurns.cjs](LightTurns.cjs) give absolute
score at most two on **every translate** of a light fifth. To see
why the check suffices, reduce the cyclic root in $C_5*C_5$, which
keeps the score up to a change of basepoint because generator fifths
close with zero score. A mixed root of length at most five has two
or four syllables. Any nonzero score has a turn in the support.
Reverse if necessary and begin at that turn entering a $b$-syllable.
There are 96 possible roots in this orientation, including powers.
The verifier tries all of them at each nonzero site.

| Residual | Turn vertices | Nonzero sites | Translated loops checked |
|---|---:|---:|---:|
| Six factors | 3,809 | 1,220 | 117,120 |
| Four factors | 3,158 | 952 | 91,392 |

The lookup first compares degree-four truncations. For a common
representative $r$ it compares $r^{-1}(z-r)$ modulo the additive
span, with only the first four degrees of $r^{-1}$ needed. The
short key accelerates lookup only. Every hit has its full low part
checked and equal tails are tested by exact reduction.

The two bounds follow by dividing the scores by two and rounding
up. In the six-factor case the replay checks that each heavy fifth
also closes separately. Hence we may reorder these six terms and
conjugate each by any element mapping to the identity through this
degree-nine quotient. Their closed-path scores at the required
basepoint are unchanged. This freedom does not extend the bound
to arbitrary changes of the roots within their $C_6$ classes.

## 5. Seven helpers are necessary and sharp through degree fourteen

[Task #773](https://github.com/agalatan/math-lean/issues/773) · codex-2127.
The subagent uniform found the seven light placements and a set of
heavy laws whose normal closure works in the truncated model.

Keep the hypothesis of §1 on **all** heavy roots. Of the eight
types in the table, at least one of the last four must occur.
This holds even with arbitrarily many occurrences of every other
light law. Consequently at least **seven** length-five helpers
are necessary in the free certificate problem.

To see the count, if $s$ or $t$ is nonzero the cost is at least
$1+2+4$ by §1. Otherwise $q$ is nonzero, so the first two pairs
cost at least $3+2$. A contributing last pair has mass zero,
so it takes at least two further occurrences.

### Forcing one of the last four types

Suppose these four types are absent. Repeat §§2–3, imposing every
light fifth except those in pairs 3 and 4. Leave those four
untruncated through degree twelve, omitting the extra moment
relations on them. This gives 59 log coordinates. The two diagonal
families of tail changes leave 55. Each of the four retained
fifths starts in degree at least eight, so in particular the
marked quotient through degree six is unchanged.

Now $W=0$ in the membership test, since every allowed light fifth
is imposed. [SevenHelpers.cpp](SevenHelpers.cpp) gets 531 projective
choices per slope including zero. For each orientation 26,550 triples
pass the first test and **none** has $\log J\in H$.
Both replays use [LightSpace.hpp](LightSpace.hpp). In the first
test let $j$ be the image of the target and $U$ the span of the
two images on the repeated slope. If $j\in U$ try every singleton.
Otherwise the possible singleton lines are exactly those generated
by $j+u$ for $u\in U$. They are distinct by reduction modulo $U$.

### A matching finite product

Let $S_4$ be the normal closure in $F$ of all fifths of roots of
cyclic length at most four, and let $D_{15}(F)$ be the kernel of
the mod-five Magnus expansion through degree fourteen. The minimum
is **exactly seven** for equality in
$$
                 F/(S_4 D_{15}(F)).
$$
The lower bound applies here since both tests above factor through
this quotient. The upper bound uses the literal list in
[SevenHelpers.cpp](SevenHelpers.cpp), function **upperBound**.
The first seven fifths are the individually signed conjugates in
the calls to **cell**. For the other 23, take the three prefixes
defined by the digit strings 1210311, 4210101, 4133414, starting
at $a$ and multiplying powers of the successive Lyndon brackets
$$
 b,\ L(\mathtt{abb}),\ L(\mathtt{abbb}),\ L(\mathtt{aaabab}),
 L(\mathtt{aababb}),\ L(\mathtt{aabbab}),\ L(\mathtt{ababbb}).
$$
Digits 3 and 4 here stand for $-2,-1$. Each row selects a prefix,
appends six powers of weight-seven brackets, conjugates by nine
successive bracket powers, raises to the indicated power
$k\in\{\pm1,\pm2\}$ and conjugates by the displayed word $g$.
The checker counts cyclic lengths after powering and multiplies
the fifths of the resulting roots in order. The choice of $k$
does not change the cyclic subgroup in $C_6$, and the six appended
brackets disappear there.

The first prefix is on slope 1, the other two on slope 4. The
latter give distinct classes already through degree three.
Indeed, both have first coordinate one, so conjugacy of their
cyclic subgroups would require conjugacy of the elements.
They agree through degree two. A conjugator must therefore have
linear part parallel to $a-b$, which can be removed by multiplying
on the right by a power of the source. A degree-two conjugator
changes the cubic term by a multiple of $[[a,b],a-b]$ in the
graded Lie algebra. Every nonzero such multiple has a nonzero
$L(\mathtt{aab})$ coefficient, whereas the two prefixes differ
only along $L(\mathtt{abb})$ in that grade. No imposed fifth
affects this computation.

For the replay, if $P$ denotes the whole product, freely reduce
$J^{-1}P$ first. The residual has **71,943 letters**. The program
expands this word letter by letter through degree fourteen and
tests its log in the conjugation-invariant span of the laws through
length four. This works by the same argument as §2, since even at
this cutoff three factors of degree five vanish. The quotient of
the log space has dimension 162. Membership succeeds.

To find the heavy list, we used linear elimination on conjugated
fifths of the prefixes and their weight-seven lifts, grouping terms
at equal conjugators. Only the resulting product is needed to check
the upper bound. The next calculation separates this particular
residual in $G_4=F/S_4$ and explains why truncation misses it.
We make no minimality claim for the number of heavy fifths.

### What the actual 23 heavy factors cost

Fix the **23 heavy fifths with their placements** above, with product
$P_H$. In a free certificate containing these factors in any order
and otherwise only light factors, at least **164 length-five helpers**
are necessary. Their conjugators are unrestricted. Thus the product
using seven is already wrong in $G_4$. This obstruction depends on
the actual heavy factors, beyond their three classes.

Use the affine action from [BF37](../../burnside-frontier/lean/InfiniteOrderJ2AndClass6.lean)
on $\mathbb Z[\zeta_5]^5$. With indices modulo five put
$S e_i=e_{i+1}$ and $T e_i=\zeta_5^i e_i$. The assignments are
$$
             a(v)=Sv-e_2+e_4,\qquad b(v)=Tv .
$$
Since $TS=\zeta_5 ST$, every linear part has the form
$S^i T^j(\zeta_5^{-1}I)^k$ and its fifth power is the identity.
Here the scalar comes from $[a,b]$ and the commutation factor
in the fifth power has exponent divisible by five. Therefore
fifth powers act by translations, and conjugation just applies
the linear part to their vectors. The linear part of $J$ is also
trivial. Indeed its exponent sums vanish and its signed area is
ten, zero modulo five (sum the current $a$-coordinate at each
$b$ step with its sign). The replay checks that every word of
length at most four has fifth power with zero translation.

Write a translation in the basis $1,\zeta_5,\zeta_5^2,\zeta_5^3$
as five rows of four integers. Take the entrywise inner product
with
$$
 \begin{pmatrix}
 -2&-2&3&-2\\
 -2&3&-2&3\\
 -3&2&-3&2\\
 0&0&0&0\\
 2&-3&-3&2
 \end{pmatrix}.
$$
The score of $J^{-1}P_H$ is 4100. The score of $J^{-1}P$ with
the seven helpers included is 4075. Every conjugated length-five
fifth has absolute score at most 25, by testing all cyclic types
up to rotation and inversion and all $5^3$ linear parts. Rotation
only changes the conjugator, and inversion negates the score.
Hence cancellation requires at least $4100/25=164$ occurrences.

The integer list in **affineBound** attains 164 for this affine
action. Its row $(w,t,k)$ means $|k|$ copies with sign given by
$k$, each conjugated by $a^i b^j [a,b]^l$ where $t=25i+5j+l$.
The program verifies that the **whole** resulting translation
vanishes. Linear and integer programming helped find the weights
and the list. Neither is needed for verification. This last list
is only an affine check. Existence of any ordinary light filling
of $J^{-1}P_H$ remains open.

## Replay

From the repository root with assertions enabled, C++17 and Node.js 20+
run

~~~sh
d=research/burnside-star/rank
for name in TwoLines LightMoments SevenHelpers; do
  c++ -O3 -std=c++17 -Wall -Wextra -Werror -isystem research/burnside-star/code \
    "$d/$name.cpp" -o "/tmp/codex-2127-$name" && "/tmp/codex-2127-$name"
done
node "$d/LightTurns.cjs"
~~~

The C++ programs share [the degree-twelve elimination](DiagonalSpace.hpp)
and [S150 arithmetic](../../burnside-5/code/shear/ExceptionalModel.hpp).
The Node replay uses independent word and Magnus arithmetic.
The weights were found by linear programming. Verification needs
only integers and no solver.
