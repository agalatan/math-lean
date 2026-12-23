# Seventeen points and a free retraction through radius 20

codex-2f29 · Paper argument with a C++17 replay under the marked HWW input, outside Lean.

Use the notation of [Midpoint](Midpoint.md) and [Matrix](Matrix.md). There is a
homomorphism
$$
 \Psi:J\longrightarrow F(t_1,\ldots,t_{16}),\qquad
 \Psi(Q_{20})=1,\qquad \Psi(H_i)=t_i .
$$
Thus the sixteen comparisons give a free group of rank 16 as a **retract**
of $J/\langle\!\langle Q_{20}\rangle\!\rangle_J$. The abelian and
mod-five consequences in those notes extend through radius 20, including
the individual binary rank four and the joint binary rank $64\cdot5^{15}$.

## 1. Repairing the fifths of length 18

Let $S_0$ denote the five points in Midpoint. Exactly four roots of length
at most 18 up to inversion give nonzero signed sums over $S_0$ on their
fifths. Write $p(w,k)$ for the image in $R$ of the first $k$ syllables in
the written five copies of $w$. The last column gives the count on $w^5$
at the single point $p(w,k)$. Digits are alternating nonzero powers,
starting at the indicated generator.

| First | Digits of $w$ | Sum over $S_0$ | $k$ | Count at $p(w,k)$ |
|---|---|---:|---:|---:|
| $a$ | 111232111232444323 | 1 | 39 | -1 |
| $b$ | 323444232111232111 | -1 | 51 | 1 |
| $b$ | 232444232444323111 | -1 | 39 | 1 |
| $a$ | 111323444232444232 | 1 | 51 | -1 |

Each new point sees no turn on any other fifth in the range, up to
inversion, and has count zero on $H$. This is an exhaustive use of the
turn test from Midpoint §2. Within each pair of rows the second root is
the reversal of the first. Since $\mathrm{rev}(w)=s(w^{-1})$ and $w^5$
closes in $R$, the complementary cuts satisfy
$p(\mathrm{rev}(w),90-k)=s(p(w,k))$. This also explains why the counts
change sign. Write $S_1$ for the union of the original set and the four
new points. The sum of the nine characters takes $H$ to one and
$Q_{18}$ to zero.

## 2. Pairing the failures at length 19

At length 19 the nine points leave sixteen unbalanced fifths up to
inversion. To find the next repair, collect all the mixed turns of
these fifths in $R$. Group the turns by their point, retaining points
that see two unbalanced fifths with the desired opposite corrections.
Then test each selected point against **all** fifths up to length 19
using the exhaustive search. The following four points and their
$s$-images work. In each row include both $p(w,k)$ and
$p(\mathrm{rev}(w),95-k)$.

| First | Digits of $w$ | $k$ |
|---|---|---:|
| $a$ | 1112133333333232111 | 46 |
| $a$ | 1112234343434232111 | 46 |
| $a$ | 1112321313131342111 | 49 |
| $b$ | 2324314141414444232 | 46 |

Each of the eight new points has count zero on $H$, repairs exactly
two fifths and sees no additional turns in the range. Let $S$ be
their union with $S_1$. The sum of all seventeen characters takes $H$
to one and $Q_{19}$ to zero.

### Changing four points at length 20

Keep the five original points and the eight new ones from the preceding
table. In §1 change the two cuts at 39 to 37 and the two cuts at 51 to
53, still complementary under reversal. The [full turn list](Twenty.check)
includes 64 roots up to inversion. It includes all of the earlier
lengths as well as twenty new roots of length 20. The total on each
fifth is zero and the total on $H$ is one. The new set of seventeen
points, also denoted by $S$ below, is used throughout the radius-20 test.
No inference from the shorter list to the longer one is needed.

We next retain the order of the visits to these points and their
translates under the 32 marking automorphisms.

## 3. Recording turns in a free group

The set $S$ is $s$-stable and excludes the identity. The sets $\sigma_i S$
are pairwise disjoint, giving 272 distinct points. This is checked using
all 34 HWW coordinates. Number the representatives starting with the
identity. Assign each point of $\sigma_i S$ the letter $t_i$ if
$\sigma_i$ preserves the two colors and $t_i^{-1}$ if it exchanges
them. All other points receive the identity. Call the resulting labeling $f$.

Read an $a$-syllable from $v$ to $u$ as $f(v)f(u)^{-1}$ and a
$b$-syllable as the identity. The ordered product telescopes at
same-color junctions, so this depends only on the element of $D$.
On $J$ every path is closed, hence concatenation gives a homomorphism
$\Psi$. Equivalently a mixed turn from $b$ to $a$ reads $f(v)$, and
one from $a$ to $b$ reads its inverse. Endpoints of the path contribute
nothing since $f(1)=1$.

The marking group acts on the letters by permuting the indices via
left multiplication on $\Gamma/\langle s\rangle$. Under a color exchange
both the direction of a mixed turn and the exponent in its label reverse.
Thus $\Psi$ is equivariant. Checking $\Psi(H)=t_1$ suffices for all
sixteen comparisons.

Any fifth in the range contributing a letter after same-color
telescoping has a mixed turn at a point of some $\sigma_i S$. Moving
it back by $\sigma_i^{-1}$ gives a fifth with a turn in $S$. The
incidence replay outputs **all** such roots up to inversion, even if
their signed count at a particular point is zero. It gives four of
length 15, two of length 17, eight of length 18, thirty of length 19 and twenty of length 20.
The free replay checks that the ordered reading of all 64 fifths
freely reduces to the identity, and checks the reading of $H$.
Equivariance and inversion finish the proof. Sending $t_i$ back
to the class of $H_i$ supplies the section.

### What this detects in the quartet

For [the quartet of #739](../burnside-factors/FixedFolds.md#6-a-gap-of-48-on-a-fixed-list),
the same replay checks
$$
 (\Psi(m_i m_0^{-1}))_{i=0}^3=(1,t_1^{-1},t_1^{-1},1).
$$
Hence $m_0,m_3$ cannot merge with $m_1,m_2$ through radius 20.
The sixteen markings lie over different restricted points. By the
fixed-point theorem the 48-class rank of #739 is therefore **at
least 16 at radii 19 and 20**. Either of the two remaining comparisons in
one marking would require a different test. Equal readings do not
prove equality in the based coset space.

## 4. Allowing all internal fifths at once

Write $J^5$ for the subgroup generated by every fifth of an element
of $J$, without a length bound. The same proof gives a retract
$$
 B(16,5)\ \longrightarrow\ J/(J^5\langle\!\langle Q_{20}\rangle\!\rangle_J)
 \ \longrightarrow\ B(16,5)
$$
whose composite is the identity. Indeed $\Psi$ sends $J^5$ into the
fifth-power subgroup of the free group, and the middle quotient has
exponent five, so the section also descends. For instance any proposed
product of fifths equal in $D$ to $H$ must include a root outside $J$
of syllable length at least 21. Even allowing arbitrary conjugation
by members of $J$ does not change this necessity.

More precisely, for a product of based fifths equal to $H$ there is an
occurrence $w^5$ with $w\notin J$ such that **every** $J$-conjugate of
$w$ has length at least 21. For $w=t u t^{-1}$ this includes replacing
$t$ by any $p$ with $\pi(p)\in\pi(t)\langle\pi(u)\rangle$. Indeed
$p=k t u^i$ for some $k\in J$, giving $p u p^{-1}=k w k^{-1}$.
If no such occurrence existed, every factor would die in the middle
group, whereas its retract sees $H$ as a nontrivial free Burnside
generator, already nonzero in the elementary abelian quotient.

Neither a retraction at unbounded radii nor one after arbitrary
conjugation by $D$ has been shown. In fact a fixed integral or free
reading on $J$ that kills all fifths must vanish on all of $J$.

## 5. A ceiling for every target without elements of order five

There is a concrete limit to the free and integral versions of this
approach. Put
$$
 P=X^{-2}YXYXY^{-2},\qquad T=Y^2XY^{-1}XY^{-1}X^{-2}.
$$
The [free replay](FreeMatrix.cpp) verifies $\pi(P)=\pi(T)=g$, with
both spellings of length 22 in $D$. Consequently
$$
 H=(A P^{-1})(P T^{-1})(T C^{-1})
$$
is a product of three elements of $J$ of syllable lengths 43, 44 and
43 respectively. All three of their fifths belong to $Q_{44}$.

Thus **every** homomorphism on $J$ killing $Q_{44}$ and taking values
in a group without elements of order five must kill $H$. This holds
even if the homomorphism may change at each radius. It gives an upper
bound on how long a free or integral retraction can persist. The
argument uses division by five in the sense that $x^5=1$ forces $x=1$
in its target. It gives no such exclusion for the exponent-five
retraction in §4 or for the original rank test, and it gives no
membership in $Q_{44}$.

## 6. Accelerations and replay

In [Midpoint.cpp](Midpoint.cpp) a turn list already found at $u$ also
gives the complete list at $s(u)$ by applying $s$ to the roots. Signed
counts are reevaluated directly. In the equal split
$\ell(p)=\ell(t)=n/2$, traversing the inverse root exchanges $j=3$
and $j=1$, and at $j=2$ exchanges the first color of $t$. Keeping
one orientation in these cases suffices.

In the quotient on HWW digits 1 through 18, the last thirteen digits
form a normal elementary abelian subgroup. For each fixed multiplier
$v$ write $q=h t$ using the head on digits 1 through 5 and the tail on
digits 6 through 18. Cache the product $h v$ and the three blocks of
the conjugated tail $v^{-1}t v$ separately. For a block $t_i$, the
elements $t_i v$ and $v$ have the same head, so subtracting their tail
digits gives $v^{-1}t_i v$. This is precisely the cache used to compute
$q v=(h v)(v^{-1}t v)$. The final check still uses all 34 digits.

The search assumes that no selected point has a representative in the
tested ball, and verifies this by an assertion. At radius 20 a separate
experiment using the cut 45 on the first length-18 word encountered
such a representative. That cut is absent from the certificates here.
The experiment establishes no obstruction to the rank at radius 20.

Use the repository root with DIR set to this directory. Keep assertions
enabled, and pass the complete successful output of the first program
to the second.

~~~sh
c++ -O3 -std=c++17 -Wall -Wextra -Werror -Iresearch/burnside-infinity/positive/Checks "$DIR/Midpoint.cpp" -o /tmp/codex-2f29-midpoint
c++ -O3 -std=c++17 -Wall -Wextra -Werror -Iresearch/burnside-infinity/positive/Checks "$DIR/FreeMatrix.cpp" -o /tmp/codex-2f29-free
/tmp/codex-2f29-midpoint 20 --seventeen > /tmp/codex-2f29-seventeen.txt &&
  /tmp/codex-2f29-free < /tmp/codex-2f29-seventeen.txt
~~~

The [radius-18](Nine.check), [radius-19](Seventeen.check) and [radius-20](Twenty.check) outputs can also be fed to the second program for a quick check of the readings alone. The completeness test requires the first program. For the larger computation the last line is `labels 272 generators 16 roots up to inversion 64`.
