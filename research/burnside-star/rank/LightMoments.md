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
in an actual free certificate. Section 6 separates the original seven
placements independently of the heavy lifts and attains seven
through degree fifteen and in BF37 simultaneously with new placements.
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

## 6. Seven helpers in the two tests together

[Task #781](https://github.com/agalatan/math-lean/issues/781).
Subagent jointverification found the paired score and the revised
light placements.

Keep exactly the three $C_6$ classes of §5, with all heavy
multiplicities, signs, lifts and conjugators allowed. Write $\rho$
for BF37. There are two different answers.

* **Fix the seven helpers of §5 with their placements.** No heavy
  list can complete them even in the joint test
  $(F/(S_4D_{12}),\rho)$. This still holds if each light
  conjugator is changed modulo $D_4$ (its image in $F/D_4$ stays
  fixed), the factors are reordered and any shorter fifths are added.
* **Allow the helpers to change.** Seven is the minimum for the
  joint test $(F/(S_4D_{16}),\rho)$. A single explicit product with
  seven length-five and 76 heavy factors passes both components.
  The freely reduced residual has **247,623 letters**. An area test
  shows that no permutation of these factors works in $G_4$.

Here $D_i=D_i(F)$ is the mod-five dimension series. Both tests
are necessary for a literal free product with these restrictions.
Neither tests equality in the ordinary Burnside group.

### Separating the original placements

The checker [JointProduct.cjs](JointProduct.cjs) uses the quotient
logarithm of §2 through degree eleven, now imposing just $S_4$.
There are 56 nonpivot columns. Let $v$ be the remainder in column
order (zero-based), and let $t$ be the integral translation vector
in the basis of §5. Define
$
\begin{aligned}
 f(v)&=3v_{10}+2v_{26}+4v_{27}+2v_{30}+2v_{40}+4v_{41}
       +v_{43}+3v_{44}+2v_{45}+2v_{49}\pmod 5,\\
 W&=\begin{pmatrix}
 0&0&9&12\\0&0&21&18\\0&12&12&0\\0&0&0&0\\0&3&3&0
 \end{pmatrix},\qquad \lambda(t)=\langle W,t\rangle,\\
 \chi(v,t)&=5f(v)+\lambda(t)\pmod {25}.
\end{aligned}
$
This score is additive on elements that have weight at least eight
modulo $S_4$ and act by translations. Indeed the bracket vanishes
through degree eleven. The checker verifies this weight for $J$,
every reduced length-five fifth and the fifths of the three prefixes.
The linear parts are trivial by §5. For $P$ the seven signed
light cells in **original**, we get

| word | $f$ | $\lambda$ modulo 25 | $\chi$ |
|---|---:|---:|---:|
| $J$ | 3 | 5 | 20 |
| $P$ | 3 | 10 | 0 |
| $JP^{-1}$ | 0 | 20 | 20 |

A $D_4$ change of light conjugator acts trivially on these logs
because $4+8=12$, and its linear part in BF37 is trivial. All
shorter laws vanish in both components.

We prove the score vanishes on **every** heavy fifth in the
specified classes. First take a displayed prefix $h$. On the pair
of coordinates apply the simultaneous conjugation differences
$(C_a-1,S-1)$ and $(C_b-1,T-1)$, with $C$ denoting left conjugation.
The routine **kills** checks zero score on $h^5$ and on every
iterated difference through length four. At length four the
log is zero and every further linear translate of the vector
is killed by $\lambda$ modulo 25, checked on all
$\zeta^k S^iT^j$ with $\zeta=\zeta_5$. Thus every longer difference
is killed. Expanding conjugations as identity plus difference
proves vanishing for all conjugates. Inverses are covered since
the generators have order five in both images.

The marked quotient $C_6$ is $F/(S_4D_7)$ since the length-five
laws start at weight eight modulo $S_4$. Both tests kill $S_4$.
Up to conjugation and raising to a power prime to five, any
root in a prescribed class therefore has the form $hu$ in both
tests, with $u\in D_7$. Taking that power scales the score of its
fifth by a unit modulo 25.

* In the log, replacing $h$ by $hu$ changes the fifth only in
  degree eleven, by $\sum_{i=0}^4 H^i U H^{4-i}$ for $H$ and $U$
  the degree-one and degree-seven terms. This follows by expanding
  the fifth power of the nonconstant part. It is central and linear
  in $U$. The 18 ordinary weight-seven Lyndon brackets span the
  layer, since seven is prime to five. All 18 changes have $f=0$
  for all three prefixes.
* In the affine action let $M$ be the translation lattice of
  $\gamma_3(F)$ and $I$ the augmentation ideal for the linear group
  $P_0=\langle S,T\rangle$. Then
  $
           \rho(D_7)\ \subseteq\ I^4M+5M .
  $
  Indeed $D_7=\gamma_7\gamma_2^5 F^{25}$ by the dimension subgroup
  formula. The two commutators $L(\mathtt{aab}),L(\mathtt{abb})$
  normally generate $\gamma_3$, since killing them makes the
  basic commutator central. Thus their translation orbits generate
  $M$, and four more commutations give $I^4M$. In $\gamma_2$ a
  nonidentity scalar linear part has zero fifth norm. With trivial
  scalar, the commutator exponent is divisible by five, and the
  fifth of the basic commutator is trivial in BF37, so the vector
  lies in $M$. Also every fifth maps into $M$ by collecting modulo
  $\gamma_3$ and using $a^5=b^5=[a,b]^5=1$ there in the action.
  This accounts for both remaining factors.

For linear part $C=\zeta^k ST^d$ of the prefix, $d=1,4$, the
translation change on taking the fifth is
$N(C)t$ with $N(C)=1+C+\cdots+C^4$ and $t=\rho(u)$, since
$N(C)C=N(C)$. The routine **norms** checks that $\lambda N(C)$
kills $M$ modulo five and $I^4M$ modulo 25 for all ten choices.
The latter test uses all fourfold products of $S-1,T-1$ on both
orbits. They suffice because these differences generate $I$ as a
right ideal, so their products generate its powers as right ideals.
Conjugation preserves $I^4M+5M$ and only changes the phase $k$
in $C$. This finishes the lift check. Adding up would give
$20=0$ modulo 25 for any completion of **original**.

The cutoff for **this score** is sharp. Multiply the seven old
conjugators on the left by arbitrary elements of $D_3$. Modulo
$D_4$ write their coordinates on $L(\mathtt{aab}),L(\mathtt{abb})$
as $(x_i,y_i)$ in list order. Translation is unchanged. The log
changes linearly, since the first change has degree at least
eleven and further commutators vanish. Testing the two brackets
at each position gives the necessary equation
$
 (1,1,4,4,4,3,2)\cdot x + (2,2,3,3,0,0,0)\cdot y =4
 \quad\text{in }\mathbb F_5.
$
Exactly $5^{13}$ of the $5^{14}$ choices clear this score.
For example $x_1=4$ and all other entries zero work for the
score. We make no claim of completion for these placements.

### A simultaneous product

The array **light** replaces the original helpers. A heavy row
$(g,i,k,s)$ chooses prefix $i$ (numbered from zero) and appends
powers of the seventeen weight-seven brackets in **tails**, in
the order given, with the signed digit convention of §5. If
$w$ is this word, the cell is $g(w^k)^5g^{-1}$. Each $k$ is
prime to five and all three classes occur. The cyclic lengths
of the powered heavy roots range from 92 to 4180. The checker
freely reduces the inverse target followed by the cells and
applies BF37 to this literal residual. Its translation is zero.

For the other component we multiply the same units in order
through degree fifteen. On $D_5$ fourfold products vanish.
Use $\log(1+Z)=Z+2Z^2+2Z^3$ in characteristic five, including
the cubic term. The conjugation-invariant span of the short logs
is again the log of their normal closure. To see this directly,
write $X,Y$ for logs of elements in that closure. The second
difference of conjugation by $\exp(X)$ on $Y$ is $[X,[X,Y]]$.
Subtracting half this from the first difference puts $[X,Y]$
in the span. Conversely triple brackets are logs of triple
commutators. The double commutator correction is central and
a linear combination of such triples, so brackets themselves
are realized as logs. Correcting a product first by its half
bracket and then by central triples realizes addition of logs.
All denominators in these class-three formulas are units.

The restricted Lyndon projection now includes fifths of
weight-three brackets. As in §2 it is triangular by initial
degree. There are 4717 columns and 224 remain after imposing
$S_4$. The whole residual projects to zero. The lower bound
of §5 applies by projection to degree fourteen. This proves
sharpness for the joint test only. In particular neither the
76 heavy cells nor any number of them has been shown to give
a full certificate with seven helpers.

### An area test rules out every ordering

Fix the **actual** 83 conjugated fifths of the simultaneous
product, including all their placements. In any order, even with
arbitrary shorter fifths inserted, they cannot give $J$ in $F$.
In particular the new residual has **infinite order** in $G_4$.

For a word $w$, trace in the BF37 lattice the translation vectors
of its successive prefixes starting at zero. The step at a letter
is the translation of that letter acted on by the linear part
of the preceding prefix. In particular a letter followed by its
inverse retraces its step. Project this path to the integer plane
as follows. First apply a fixed linear part $U=\zeta^k S^i T^j$
to every vector, then take row zero. For row entry
$\sum_{s=0}^4 c_s\zeta^s$ use the two coordinates
$
                  (x,y)=(c_1-c_0,\ c_2-c_4).
$
They are independent of the redundant choice of coefficients.
Record the displacement $d_U$ and signed double area
$A_U=\sum (x\,\Delta y-y\,\Delta x)$ of the projected path.

The routine **area** updates the linear state by right
multiplication. At $a$ the step comes from $-e_2+e_4$ in the
current frame, then $(i,j,k)$ changes to $(i+1,j,k+j)$.
At $A$ first undo this change and then take the negative step.
The letters $b,B$ only change $j$. For any fixed starting frame
and words $v,w$ with identity linear part, concatenation gives
$
 d_U(vw)=d_U(v)+d_U(w),\qquad
 A_U(vw)=A_U(v)+A_U(w)+\det(d_U(v),d_U(w)).
$

For every nonempty word of length at most four, its fifth
has identity linear part and zero displacement and area in
**every** starting frame. The checker runs all
$(4+16+64+256)\cdot125=42500$ cases. Consequently a conjugated
short fifth contributes zero. The middle loop based at the
end of the conjugator has zero area even after translation
because its displacement is zero. The return path retraces
the conjugator. In particular on $\ker\rho$ each $A_U$ is an
integer homomorphism killing $S_4$.

For the literal residual $r$ the areas in frames
$I,\zeta I,\zeta^2 I$ are respectively $64540,27200,44680$.
Since $\rho(r)=1$, already the first value proves infinite order
modulo $S_4$. To keep the obstruction after rearrangement use
$
             A_I+3A_{\zeta I}+A_{\zeta^2 I}
                   =190820\equiv20\pmod{50}
             \qquad\text{on }r .
$
Each cell has identity linear part. Interchanging adjacent cells
changes each area by twice the determinant of their displacements,
up to sign, leaving the displacement of the whole path unchanged.
The weighted sum of these changes is divisible by 50 for every
one of the $\binom{83}{2}=3403$ pairs, checked in
**rejectReorderings**. This proves the claim for all permutations.
The test does not rule out changing the roots or their placements.

### Exact lattice obstruction for every ordinary lower-central tail weight

[Task #815](https://github.com/agalatan/math-lean/issues/815), following
[task #812](https://github.com/agalatan/math-lean/issues/812) and
[task #781](https://github.com/agalatan/math-lean/issues/781) ·
codex-2127.  Change each of the 76 heavy roots on the right by an
arbitrary element of the ordinary lower-central subgroup
\(\gamma _7(F_2)\), keeping its placement and exponent.  The
area-plus-degree-fourteen score still cannot be cleared while preserving
both the degree-fifteen quotient and the **exact integral** BF37
translation.  The literal finite calculation covers weights seven to
eleven; the BF37 translation-module calculation below closes all deeper
ordinary weights at once.

Here is the second area used in this test.  Write the BF37 translation
lattice in the twenty-coordinate basis obtained by subtracting the
fifth entry of each row.  The integer alternating form \(B\) on this
lattice is the upper-triangular coefficient string `w6Rank` in
**HeavyRootLattice.cjs** (base 25, in lexicographic pair order).  For a
path with successive BF steps \(v_s\), put
\[
 \mathcal A_B=-\sum_s B(v_s,v_1+\cdots+v_{s-1})\pmod {25}.
\]
Thus concatenation has the usual bilinear cross term.  The checker
tests every word of length at most four in every one of the 125 BF
frames: all 42,500 fifth-power loops have zero displacement and zero
\(\mathcal A_B\).  A conjugate has the same value, because the middle
loop has zero displacement and the return path retraces the outgoing
path.  Hence this area kills every inserted relation from \(S_4\).
On the original residual its value is 5 modulo 25, while the separate
degree-fourteen summand is zero.

At weight seven there are \(18\cdot76=1368\) change columns.  Their
twenty BF37 coordinates form an integer matrix \(A\) of rational rank
twenty with
\[
 {\rm SNF}(A)=\operatorname{diag}(5^8,25^{12}).
\]
In particular reduction of \(A\) modulo five loses all twenty
equations.  It is not enough to split \(A/5\) into two base-five
digits: the second digit contains carries.

The checker instead saturates the row lattice itself.  Divide the
common factor five.  Row-reduce modulo five while carrying the exact
integer row operations.  Every zero row gives an exact combination
divisible by five; divide it by five and repeat.  One such enlargement
already gives a twenty-row basis of full rank modulo five.  This is the
five-saturation of the rational row space.  The integral kernel of
\(A\) is a direct summand, because its quotient is the free image of
\(A\).  Its reduced annihilator therefore has dimension twenty and is
exactly the reduction of this saturated row space.

Adjoin these saturated rows to the 224 degree-fifteen rows.  Their
rank over \(\mathbb F_5\) is 123, and adjoining the score row still
gives 123.  Thus every integral combination of the weight-seven
changes which preserves BF37 exactly and preserves degree fifteen
also preserves the nonzero score.  Adjoining all
\(30\cdot76=2280\) weight-eight columns, saturating the combined
matrix again, gives the same ranks 123 and 123.  The 56 new
weight-nine Lyndon tails add 4,256 columns, for 7,904 in total; the 99
new weight-ten tails add 7,524 more, for 15,428 in total.  At each stage
the exact BF matrix still has entry gcd five, the saturation terminates
after one divided-relation step, and the two ranks remain 123 and 123.
The 186 weight-eleven tails add 14,136 columns, for 29,564 in total,
with the same gcd, one saturation step and ranks 123 and 123.

There is a quadratic point in passing from individual columns to
simultaneous root changes.  Displacement changes for every column are
divisible by five, so the \(B\)-cross term between changes in distinct
cells vanishes modulo 25.  For two tails inserted into the same root,
let \(X_r,Y_r\) be their BF translations acted on by the linear part
of \(gw^r\), for \(1\le r\le5\).  The remaining mixed term is
\[
 \sum_r B(X_r,Y_r)+
 \sum_{r<s}\bigl(B(X_r,Y_s)+B(Y_r,X_s)\bigr).
\]
The 389 Lyndon tails through weight eleven have 129 distinct full BF
translation vectors modulo 25.  Since the displayed expression is
bilinear, it suffices to check
\(76\cdot129^2=1264716\) ordered cell/translation-pair cases.  They all
vanish.  Through weight ten the corresponding numbers are 203 tails,
92 translation vectors and 643,264 checks.  Through weight eight the 48
tails reduce to 34 translation
vectors, so the current checker uses \(76\cdot34^2=87856\) cases; this
is the compressed form of the earlier raw
\(76\cdot48^2=175104\)-case audit.  Bilinearity then handles arbitrary
integral combinations, and the signed outer power only scales the
result.  In the Magnus calculation two tails first
interact in degree at least \(7+7+3=17\); a single change starts in
degree eleven, so interaction with another fifth starts in degree
sixteen.  Neither affects the degree-fifteen rows.  These checks prove
that the single-change columns really add for simultaneous changes.

Hall--Lyndon collection now gives the promised interpretation of the
finite columns: modulo \(\gamma_{12}(F_2)\), every element of
\(\gamma_7(F_2)\) is a product of integral powers of the Lyndon
commutators of weights seven through eleven.  The preceding linear and
mixed-term checks therefore cover the whole quotient
\(\gamma_7/\gamma_{12}\), rather than only one tail at a time.

It remains to pass from the finite list to every deeper ordinary tail.
The BF37 image is an affine group \(M\rtimes H\), where \(H\) is the
class-two Heisenberg group of order 125.  Its third lower-central image
is contained in the abelian translation module \(M\), generated by the
translations of `[a,b,a]` and `[a,b,b]`.  From there, bracketing with
`a` or `b` is just the finite-difference operator
\[
 \Delta_a(v)=a\cdot v-v,\qquad \Delta_b(v)=b\cdot v-v.
\]
Consequently the entire BF37 lower-central image can be computed without
enumerating commutator words.  In the twenty cyclotomic difference
coordinates modulo 25 its dimensions, using the divided scale once every
entry is a multiple of five, are
\[
\begin{array}{c|rrrrrrrrrrrrrrr}
n&3&4&5&6&7&8&9&10&11&12&13&14&15&16&17\\ \hline
\dim&2&4&6&4&2&1&16&14&11&9&6&4&2&1&0.
\end{array}
\]
Every translation from weight nine on is divisible by five, and the
weight-seventeen image is zero modulo 25.  The 335 exact weight-twelve
Lyndon commutators span the full nine-dimensional divided weight-twelve
layer.  Thus nine literal tails control every BF37 image of weight at
least twelve.  They do not by themselves control the intrinsic path-area
coordinate; that coordinate is handled separately below.

There is also no missing Magnus coordinate.  If a tail \(T\) starts in
augmentation degree \(n\), the linear part of
\((wT)^5w^{-5}\) is the norm
\[
 \sum_{r=0}^4\operatorname{Ad}(w)^rT.
\]
Writing \(\operatorname{Ad}(w)=1+D\), the hockey-stick identity gives
\(\sum_{r=0}^4(1+D)^r=D^4\) in characteristic five through the relevant
degrees.  Hence the linear change starts in degree \(n+4\), while every
nonlinear term starts in degree at least \(2n\).  For \(n\ge12\) both are
invisible through degree fifteen.

For the nine weight-twelve basis tails in all 76 cells, the checker has
684 columns.  It verifies all \(76\cdot9^2=6156\) deep/deep area
polarizations and all \(76\cdot129\cdot9=88236\) low/deep
polarizations of the displacement cross terms.

There is an additional intrinsic-area kernel because the alternating form
(B) is not (H)-invariant.  Retain all twenty translation coordinates
and the area of a tail in each of the 125 starting frames.  At weight
twelve all 145 coordinates are divisible by five, so this exact central
cover is an (mathbb F_5)-module.  Closing the 335 weight-twelve Lyndon
images under conjugation by (a,b) gives dimension sixteen.  Its
translation projection has dimension nine and its kernel has dimension
seven.  For every one of the seven kernel basis vectors, every starting
frame and all 120 noncentral order-five elements (h\in H), the checker
verifies
\[
       \sum_{r=0}^4 z(fh^r)=0.
\]
These are 105,000 exact norm checks.  The lower-central ranks of the full
frame-area cover at weights twelve through seventeen are
(16,9,5,2,1,0).  Thus the intrinsic kernel contributes zero to every
five-frame heavy-root norm and no deeper central coordinate is omitted.

Finally append the 684 translation-basis columns to the full 29,564
finite matrix.  On the **unsaturated** rows consisting of degree fifteen
and ((\mathrm{BF}/5)\bmod5), the combined rank is 112 and remains 112
after adjoining the score.  This is the compatibility check used for the
deep reduction: it depends only on BF modulo 25, exactly the precision at
which the nine-dimensional tail basis spans.  As a separate audit on the
literal columns, exact BF row-lattice saturation gives ranks 123 and 123.
The saturated equality is not used to transfer the deep basis, since that
would require an additional BF-mod-125 reduction.

Every column is obtained from the literal changed root, not from a
linearized formula.  [HeavyRootLattice.cjs](HeavyRootLattice.cjs)
replays the Smith form and the exact saturation:

~~~sh
node research/burnside-star/rank/HeavyRootLattice.cjs
node research/burnside-star/rank/HeavyRootLattice.cjs --max-weight 11 --uniform-tail
node research/burnside-star/rank/HeavyRootLattice.cjs --max-weight 11 --uniform-tail --restricted-tail
node research/burnside-star/rank/UniformTailClosure.cjs
node research/burnside-star/rank/UniformTailClosure.cjs --restricted-cover
node research/burnside-star/rank/HeavyRootLattice.cjs --reorder-tail
~~~

The first command optionally uses Python with SymPy to cross-check the Smith
form; its pure-JavaScript saturation asserts the same 5-adic ranks when
SymPy is unavailable.  The second is the long ordinary all-column replay;
the third adds the restricted-fifth columns and polarizations.  The fourth
independently replays the ordinary translation-plus-125-frame-area module
and its seven-dimensional kernel. The fifth checks the entire restricted
cover modulo 25.  The long ordinary replay
also asserts the 42,500 short-law checks, the 1,264,716 low/low checks,
the 6,156 deep/deep checks, the 88,236 low/deep checks and both the
unsaturated 112/112 and saturated 123/123 ranks rather than merely printing
them.

This closes exactly the ordinary lower-central tail freedom in these 76
fixed heavy cells.

### The restricted fifth component

[Task #817](https://github.com/agalatan/math-lean/issues/817) ·
codex-2127.  The remaining part of a lift in the marked quotient is also
finite and closes.  The dimension-subgroup formula used above is
\[
 D_7=\gamma_7(F_2)\,\gamma_2(F_2)^5\,F_2^{25}.
\]
The preceding calculation handles the first factor.  For the second, write
the BF37 image of \(c\in\gamma_2\) as a scalar phase
\(\zeta^e\) and a translation \(t\in M\).  If \(e=0\), the BF image of
\(c^5\) is the translation \(5t\).  If \(e\ne0\), its displacement is zero
because \(1+\zeta^e+\cdots+\zeta^{4e}=0\).  The translation quotient alone
does not determine the intrinsic area of \(c\), so the replay retains that
area in every one of the 125 starting frames.

The exact BF module calculation selects eleven literal Lyndon tails of
weights three through eight spanning \(M/5M\).  The weight-nine layer is
already divisible by five, so no deeper translation direction is missing.

The frame-area cover of \(\gamma_3\) is computed over \(\mathbb Z/25\).
For closed walks its product is addition plus the alternating cocycle
\(B\) in the area coordinate, with bracket \(2B\). Since 2 is a unit,
generating a subgroup in these coordinates is equivalent to closing the
generators under module operations and the bracket. Closing the two
weight-three generators under this operation and conjugation by
\(a,b\) gives 12 unit pivots and 42 pivots divisible by five.

With phase zero, taking the fifth multiplies the cover coordinates by
five. The reduction of the cover modulo five has dimension 12, with
translation rank 11 and a one-dimensional area kernel. This kernel has
zero five-frame norm from each of the 125 starting frames along each of
the 120 noncentral elements of \(H_3(\mathbb F_5)\). These 15,000 checks
allow the eleven translation representatives to account for every
phase-zero fifth in the heavy cells.

With phase one, write \(c=qv\) with \(q=[a,b]\) and \(v\in\gamma_3\).
The literal relation \(q^5=1\) holds in the cover. Thus \((qv)^5\)
is the ordered product of the five conjugates \(q^{-j}vq^j\) with
\(j=4,3,2,1,0\). In the cover it is a polynomial of degree at most two
in the coordinates of \(v\), since conjugation is linear and the product
has a bilinear correction. Its values on the 54 module generators and
its 1,485 second differences, including diagonals, are zero modulo 25.
They determine the polynomial by expansion on any linear combination of
those generators. For any other nonzero phase, raise \(c\) to a power
prime to five giving phase one. Its fifth is the corresponding prime-to-five
power of \(c^5\), so \(c^5\) itself vanishes in the finite 5-group cover.

There is no remaining degree-fifteen coordinate. In the nonzero phase,
the leading term of \(c^5\) is a multiple of that of \(q^5\) in degree
ten. At degree eleven the new term is the derivative of the fifth-power
map at the degree-two component of \(q\) in the direction of the
degree-three change. The latter is a bracket with a degree-one element,
since \(L_3=[L_1,L_2]\) and \(L_2\) is generated by the leading term
of \(q\). The derivative is the same bracket with the leading term of
\(q^5\), by the Leibniz rule. Both terms vanish modulo the normal
closure of \(q^5\) and degree twelve. The outer fifth norm then raises
the first possible term by four degrees. In phase zero, \(c\) starts
in degree three and \(c^5\) starts in degree fifteen.

The \(F^{25}\) factor starts in Magnus degree 25. In the frame-area
cover, \(w^{25}\) can have nonzero translation modulo 25, for example
when \(w=\mathtt{aabaB}\). To include it, collect \(w^5\) modulo
\(\gamma_3\): because its frame is trivial, it is a product of an
element of \(\gamma_3\) and powers of \(a^5,b^5,q^5\). These three
words vanish in the cover, so \(w^{25}\) is the fifth of a phase-zero
element there.

The literal replay uses 124 nonzero weight-two/three labels and the eleven
translation-basis tails at phases zero and one, in every heavy cell: 11,096
columns.  All 8,436 nonzero-phase columns have zero BF displacement, the
complete restricted block has BF/5 rank one and degree-fifteen rank zero,
and the combined low, deep and restricted matrix has unsaturated
BF/5-plus-degree ranks 112/112 without/with the score. The columns in
the saturated literal-column audit are checked separately. There is also
a shorter independent check of the combined rank in `--reorder-tail`.
The 684 deep columns and the 836 phase-zero representative columns, both
with degree-fifteen coordinates zero, each span the same line in the
21 BF/5 and score coordinates: the two separate ranks and the rank of
their union are all one. Thus adding the whole restricted block to the
ordinary 112/112 replay leaves both ranks unchanged. The literal replay also checks all
\(76\cdot2\cdot11^2=18{,}392\) ordered second differences, including the
diagonal.  They vanish in both BF/5 and the score, proving linearity for
arbitrary products and powers of translations rather than only for the
chosen basis words. Products of restricted tails in the same root have
zero mixed area because their translations are multiples of five.
For mixing an ordinary and a restricted change in the same root, the
ordinary translation need only be read modulo five. Its span has
dimension two, with the deep ordinary translations zero at that
precision. The 1,672 checks on pairs of the two ordinary and eleven
restricted translation directions give zero mixed area in all 76 cells.

The same calculation excludes permutations of the 83 cells *after*
their roots are lifted. For the area, write a changed displacement as
\(p_i+5u_i\). The effect of an adjacent swap, up to sign, is
\(2B(p_i+5u_i,p_j+5u_j)\). The \(u_i,u_j\) term vanishes modulo 25.
The `--reorder-tail` replay checks \(B(p_i,p_j)=0\bmod25\)
and \(B(u_i,p_j)=0\bmod5\) for every generating displacement change
and every original displacement, giving 3,403 original pair checks and
243,688 mixed pair checks after deduplication. The cover reductions
above supply the finite lists for the ordinary and restricted tails.
For the Magnus projection, the same replay verifies that all 83
original factors are in filtration degree at least eight modulo
\(S_4\). Lifting a root by \(D_7\) preserves that property, so the
commutator of two changed factors is in degree at least sixteen modulo
\(S_4\). All parts of the obstruction are invariant under adjacent swaps.

The obstruction now covers every \(D_7\)-lift and ordering of these
fixed cells. The three \(C_6\)-classes, placements, exponents and the
cell multiset are fixed throughout. The ordinary-group status of
\(J_2\) and infinitude remain open.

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
node "$d/JointProduct.cjs"
~~~

The C++ programs share [the degree-twelve elimination](DiagonalSpace.hpp)
and [S150 arithmetic](../../burnside-5/code/shear/ExceptionalModel.hpp).
The Node replays use independent word and Magnus arithmetic.
The weights were found by linear programming. Verification needs
only integers and no solver.
