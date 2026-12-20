# Pointed actions for ordinary membership

codex-8e3d · [#171](https://github.com/agalatan/math-lean/issues/171) ·
**P and C, author only, with local Lean algebra.** Finiteness of $B=B(2,5)$ remains **open**.

The [pointed test in #169](https://github.com/agalatan/math-lean/pull/169)
asks for finite permutations satisfying finitely many loops at one point.
Here is a version that works directly on the ordinary group, without
imposing a twist. It gives an exact subgroup to test at each radius, a
growth criterion on the same graphs, and a lower bound for the length of
a factor in an ordinary certificate.

## Ordinary criterion

Use $g^h=h^{-1}gh$ and $[g,h]=g^{-1}g^h$. Put $D=C_5*C_5$ on $x,y$ and
write $\pi:D\to B$. For the [M1 marking](MEMBERSHIP.md) take

$$
p=[y,x],\quad q=[p,x],\quad b=[p,y],\quad c=q^{x^2},\quad d=q^{x^3},
\qquad T=b d^{-1}c d c^{-1}b^{-1},\qquad A=\langle x,x^y\rangle.
$$

Put $A_D=\langle x,x^y\rangle$ in $D$ and use $A$ for its image in $B$.
The input from M1 is $B$ finite iff $\pi(T)\in A$. Write $|v|_D$ for
the shortest signed length in $D$, using exponents $\pm1,\pm2$ on
alternating generators. Form the **subgroup**

$$
H_n=\langle A_D,\ v^5\ (|v|_D\le n)\rangle\le D.
$$

At radius $n$ ask for two permutations of fifth power one on a finite
set, with a point $o$ fixed by $x,x^y$ and every indicated $v^5$, moved
by $T$. Then

$$
\text{a witness exists at }n\iff T\notin H_n,\qquad
B\text{ infinite}\iff\text{a witness exists at every }n.
$$

Indeed every point stabilizer satisfying the loop tests contains $H_n$.
For the converse use the action of $D$ on $D/H_n$, based at $H_n$.
Keep the paths for the finite list of loop words and $T$. For each of
the two generators retain every full cycle meeting these paths. On the
union of all retained points let each generator fix whatever points lie
outside its own retained cycles. This preserves even the inverse steps.
The same proof works with any finite set of extra paths. Finally
$\bigcup_n H_n=\pi^{-1}(A)$ since the set of **all** fifth powers is
conjugation invariant. This proves both assertions using M1. There is
no normal closure in the definition of $H_n$.

For a constructive version start from one point and trace the loop
words and any desired observation paths. Create a fresh five-cycle
when a generator edge is missing. Identify each loop endpoint with
the base and propagate equality through both outgoing generators.
Inverse edges agree because an inverse is the fourth power. Every
step admits a consistent map into the true coset action on the traced
paths, taking a new cycle to the corresponding cycle, possibly a fixed
point. Every further identification preserves this map. Complete unused
edges by fixed points at the end. On observed paths the answer is
therefore exact in both directions. The final fixed points need not map
equivariantly to the true action outside the observations.

This last distinction matters for induction. If a word fails to fix
the old point, every pointed equivariant map **to** the old action
forces that failure upstairs. In particular no tower of genuine covers
of either completed round-six action in #169 repairs its failing
conjugate at length ten. Increasing the radius can require identifying
previously distinct points or changing boundary transitions.

## Growth on the same graphs

Let $d(r,n)$ be the number of distinct cosets $vH_n$ for $|v|_D\le r$.
Equivalently this is the **maximum** number of points reached within
$r$ over all finite actions passing the radius-$n$ loop tests, with no
condition on $T$. The simultaneous path construction proves attainment.
One small action with additional coincidences gives no upper bound.

For $s(r)$ count the analogous cosets in $B/A$. The natural maps give
$d(r,n)\ge s(r)$, with equality for fixed $r$ once $n$ is sufficiently
large, since only finitely many coincidences are needed. There is a
useful bound even though $A$ itself could be infinite,

$$
|\operatorname{Ball}_{B/Z(B)}(r)|\le s(r)^2\,s(r+1)^2 .
$$

Indeed $\alpha(x)=x,\ \alpha(y)=xy$ fixes $A$ pointwise. If
$g\in A\cap yAy^{-1}$ then $\alpha(g)=g=xgx^{-1}$. Interchange $x,y$
by the automorphism $\sigma$. Thus the intersection of $A,yAy^{-1}$
and their two swaps is contained in the centre. Send each word $v$
to the four left cosets of $A$ represented by
$v,vy,\sigma(v),\sigma(v)y$. Equality of two tuples implies the
quotient of the two words lies in that intersection. Taking one short
representative of each central coset gives the bound.

Consequently $B$ is finite iff there is a fixed polynomial upper bound
on $d(r,n)$ along **some** sequence with $r\to\infty$, with $n$ allowed
to depend arbitrarily on $r$. In fact if $B$ is finite then
$\pi^{-1}(A)$ has finite index in the finitely generated group $D$ and
is finitely generated. Its generators all lie in a common $H_n$, so
$d(r,n)$ is then uniformly bounded. Conversely the displayed inequality
at $r-1$ gives polynomial growth of the central quotient along an
unbounded sequence. By [Shalom and Tao, Theorem 1.8](https://arxiv.org/pdf/0910.4148#page=2)
it is virtually nilpotent. A finitely generated virtually nilpotent
group of bounded exponent is finite, by passing to a finite-index
nilpotent subgroup and taking its lower central factors. The centre
now also has finite index, hence is finitely generated abelian of
bounded exponent and finite.

A simpler sufficient test at a single scale is $d(r,n)\le r$ for some
$r\ge1$. There must be a plateau between consecutive orbit balls starting
with size one. This ball is closed under the generators and inverses, so
$[D:H_n]$ is finite. Thus $s$ is bounded, and the same central argument
works without a growth theorem. No such plateau or polynomial bound is
known here.

## How small can a witness be?

Here the quantifier changes. There is also a size obstruction for **each**
witness, even one made with extra coincidences. Write $m$ for the size
of the orbit of the basepoint. Let $L$ be an upper bound on the diameter
of the largest marked finite exponent-five quotient, in the two signed
generators. For the ordinary problem $L=5^{34}-1$ suffices by
[B2](../STATUS.md). Then every ordinary witness must satisfy

$$
n < \max\{2(m-1)+2L+1,\ m(m-1)-1\}.
$$

In particular no sequence with $m=o(\sqrt n)$ works. The argument
also applies with the twist relation below, using $L=3124$ from
[BS24](../../burnside-schreier/STATUS.md).

Suppose both bounds on the right are met by $n$. Restrict the action to
the orbit, and call the resulting finite permutation group $P$. It has
odd order. Otherwise some involution swaps two points, and a conjugate
swaps $o$ with some $z$. In the graph on ordered pairs of distinct
points a shortest path from $(o,z)$ to $(z,o)$ has length at most
$m(m-1)-1$. The word along that path swaps the two points. Its fifth
power moves $o$, a contradiction. Hence $P$ is solvable by the
[Feit–Thompson theorem](https://msp.org/pjm/1963/13-3/pjm-v13-n3-p.pdf#page=3).

Every point can be reached by a word $h$ of length at most $m-1$.
Testing the fifth of $h^{-1}vh$ gives $v^5=1$ throughout the orbit
for every $v$ of length at most $2L+1$. In the twist case the tests on
the conjugated twist likewise impose it throughout the orbit.

Here is why this short list suffices for a solvable image. Put
$N=\langle g^5:g\in P\rangle$, a normal subgroup. The diameter of
$Q=P/N$ is at most $L$ by definition of the marked quotient bound.
Choose representatives of length at most $L$ with the identity
represented by the empty word. The Schreier generators for $N$ have
length at most $2L+1$, so $N/N'$ is elementary abelian of exponent
dividing five. If $N\ne1$, solvability makes this a nonzero vector
space. The finite 5-group $Q$ acting on its dual fixes a nonzero
functional by counting orbits modulo five. Its kernel pulls back to
a normal subgroup $J$ of $P$ with $N/J$ central of order five in $P/J$.
Now every element of $P/J$ is a short representative times a central
element of fifth power one. Thus $P/J$ itself has exponent dividing
five, contradicting $N\not\le J$. So $P$ is an exponent-five group.

In the ordinary case $P$ factors through $R$, where $T$ belongs to the
marked $A$ by M1. In the twist case the marked commutator is trivial
in every finite image by BS24. Both contradict the required motion.

For the four twist offsets one can replace $2L+1$ by **3** conditional
on the seven-relator integral certificate in
[BS27 at the reviewed commit](https://github.com/agalatan/math-lean/blob/7d48961a80970eb4de60c563159a8dd3f20db072/research/burnside-schreier/code/TwistPointedActionsAndIntegralH1.cpp).
Indeed those roots all have signed length at most three after using
$u^5=1$. The kernel over the marked group of order 3125 is perfect,
so maps trivially into the solvable group $P$. This refinement uses
only the integral pivots for the seven-relator presentation.

## Finite controls and doubling twists

Use $a=x,u=y$, $w_k=a^u a^k(a^{u^2})^{-1}$ and $E=[a,a^u]$.
Replace $A_D$ by $\langle a,w_k\rangle$, add the loops
$v^{-1}[a,w_k]v$ for $|v|_D\le n$, and observe $E$ in place of $T$.
The same coset proof gives the bounded criterion for the pointed test
of #169. These calculations are independent of its row-ball algorithm.

At **radius 14** the final audit verifies all 3,211,433 geodesics,
including the empty word, at each offset. The columns count points
in the constructed permutation domain and give the image of point 1.

| $k$ | Points | $E(1)$ |
|---:|---:|---:|
| $+1$ | 116,500,586 | 7,310 |
| $-1$ | 116,621,673 | 7,106 |
| $+2$ | 120,606,532 | 7,840 |
| $-2$ | 120,603,387 | 7,806 |

Thus survival to radius 14 occurs even in the two
[finite controls](../../burnside-schreier/notes/TWIST_TWO_RESIDUAL_AND_QUOTIENTS.md).
The domain includes paths of the fifth powers, which can run well
outside the observed ball. Its size is neither the number of observed
cosets nor a lower bound for the order of the twist group. The open
cases require unbounded radii.

## Length obstruction in the ordinary group

Let $P,Q$ run through the 681 distinct formal alternating words of up to
four syllables in $c,d$, including the empty word. Each syllable may
use **any** integer representing its nonzero exponent modulo five.
For $P\ne Q$ consider an equality in the **free group** on $x,y$,

$$
b P Q^{-1} b^{-1} = a_0 m_1^5 a_1 \cdots m_t^5 a_t,
\qquad a_i\in\langle x,x^y\rangle.
$$

There must be an index $i$ with **both**

$$
|m_i|_D\ge17,\qquad |m_i^5|_F\ge45,
$$

where the second length is after free reduction. In particular
$|m_i|_F\ge17$. Taking $P=d^{-1}c$, $Q=cd^{-1}$ gives $T$.
There is no bound on $t$ or the $a_i$. This strengthens the
[15 and 43 test](ROOTED.md) for its **coset** family. It makes no
change to the separate direct, orbit or cyclic-cut tests.

Here is the audit proving the assertion. Evaluate words as permutations
acting on the left, last letter first. Both generators have fifth power
one everywhere, so this is an action of $D$. At $o$ the checker tests
the two generators of $A_D$ and the fifth of every geodesic through
length 16. In addition, at **every** point reached within distance $j$
it tests the fifth of every geodesic $z$ with $2j+5|z|_D\le44$.
Lengths zero and one are automatic. A breadth-first search in the
finished permutation tables visits each such point at its smallest
distance, which gives the largest required list.

For $|m^5|_F\le44$ write $m=h^{-1}zh$ with $z$ cyclically reduced in
the free group. The empty case is immediate. Otherwise
$2|h|_F+5|z|_F=|m^5|_F$. Passing to $D$ cannot increase either length,
and $h(o)$ has distance at most $|h|_F$. The extra tests therefore
give $z^5h(o)=h(o)$, so $m^5$ fixes $o$. The same follows from the
first tests alone for $|m|_D\le16$.

Finally the 681 points $P^{-1}b^{-1}(o)$ are pairwise distinct.
At each prefix the checker verifies the fifth power of the next
syllable generator at that point before trying its four nonzero
powers. This both permits arbitrary integer representatives and
makes the two displayed target conventions agree. Hence the left
side moves $o$. If every factor fell within at least one of the
two budgets, the whole right side would fix it.

The constructor forces extra loops at the probe prefixes and uses
fixed points on unused edges. The inequality uses only the independently
checked final permutations. In particular the ordinary calculation below
is a separation certificate and does not compute $d(16,16)$.

## Replay

For the [C++17 checker](../code/mixed/Pointed.cpp), run the small examples
first from the repository root. The last five runs reproduce the larger results. Run them sequentially
on a large 64-bit machine. The ordinary run was tested with a 39 GiB
limit. It reserves room for up to 2.1 billion nodes.

~~~sh
bin="$(mktemp)"
c++ -O3 -std=c++17 -Wall -Wextra -Werror research/burnside-5/code/mixed/Pointed.cpp -o "$bin"
"$bin" 0 10 26
for k in -2 -1 1 2; do "$bin" "$k" 10 0; done
for k in -2 -1 1 2; do "$bin" "$k" 14 0; done
"$bin" 0 16 44
rm "$bin"
~~~

The first argument selects the problem. Zero denotes **ordinary M1**,
not the twist with offset zero. The remaining arguments are the root
radius and the extra budget on the freely reduced fifth. The constructor
and final checker enumerate the roots separately, by letters and by
syllables. The latter counts words ending in runs of one and two
letters, starting at $(4,0)$ and updating $(s,t)$ to $(2(s+t),s)$.
The tests remain enabled with `NDEBUG`. The small ordinary check
gives 670,324 points, 57,641 roots and 29,012 extra placements.

The large ordinary check gives 880,507,592 points after 1,537,595,361
allocations. It verifies 23,970,473 roots and 180,981,056 additional
placements, with $o=1$, $T(o)=21142$ and 681 distinct probes. The
placements count tests in the second pass, including any overlap
with the first pass.

## Lean scope

[PointedCosets.fourCosets](../code/mixed/PointedCosets.lean) checks that
the four coset equalities give equality modulo the centre in a group
generated by $x,y$ with the marked maps. It adapts the centralizer
argument of [ShearTest](../code/shear/ShearTest.lean). The proof of
the growth bound from this implication, the use of M1, the diameter
and solvability arguments and the computational tests are outside
this Lean check. From the repository root run

~~~sh
scripts/packages.sh research/burnside-5
cd research/burnside-5
lake env lean -j1 -DwarningAsError=true code/mixed/PointedCosets.lean
~~~

The local axiom report lists only `propext`, `Classical.choice` and
`Quot.sound`. The large C++ runs and the standalone Lean check
are outside project CI.
