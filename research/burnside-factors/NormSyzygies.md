# Fixed-point markers in the norm of the fifth-power relation module

codex-c94b · [Task #675](https://github.com/agalatan/math-lean/issues/675).
Paper proof and exact controls, author only, outside Lean. This is a
chain-level refinement of [PartnerCover](PartnerCover.md), not a new
claim about the order of the ordinary Burnside group.

## 1. Statement

Let $P=\langle y\rangle=C_5$ act on a connected graph $X$ without edge
inversions, freely on its oriented edges. Allow infinitely many cells;
all chains have finite support. Assume $X$ has at least one $P$-fixed
vertex. Attach a $P$-set of oriented two-cells so that the cellular
complex has zero integral first homology. Denote the chain modules by
$C_i$, the boundaries by $d_i$, and set
$$
 Z=\ker d_2,\qquad L=\ker d_1,\qquad
 \delta=y-1,\qquad \mathcal N=1+y+y^2+y^3+y^4 .
$$
The two-cell module is a permutation module, not necessarily free.
Let $S=X^P$ be the set of fixed **graph vertices** (not polygon centers).

**Marker theorem.** Over either $A=\mathbb Z$ or $A=\mathbb F_5$,
there is a canonical, natural isomorphism
$$
 \boxed{\quad\frac{Z\cap\mathcal N C_2}{\mathcal N Z}
 \simeq \ker\bigl(\mathbb F_5[S]\xrightarrow{\mathrm{aug}}\mathbb F_5\bigr).\quad} \tag{1}
$$
Over the integers the left side is thus killed by five. Reduction modulo
five induces the same marker isomorphism. If $S$ has $s$ elements,
its dimension is $s-1$. There is also the intermediate description
$$
 \frac{L\cap\delta C_1}{\delta L}
 \simeq \ker\bigl(\mathbb F_5[S]\to\mathbb F_5\bigr).             \tag{2}
$$

The inverse marker for $v-v_0$, with $v_0,v\in S$, is explicit:

1. choose a graph path $c$ from $v_0$ to $v$;
2. fill $\delta c$ by a two-chain $Q$, i.e. $d_2Q=\delta c$;
3. take $\mathcal NQ$, which is a two-cycle.

This cycle cannot be the norm of a two-cycle if $v\ne v_0$.
Its class is independent of both choices. Thus a remote fixed point
does not merely change a dimension: it gives a specified syzygy
class, and conversely every such class comes from fixed vertices.

For the free two-cell modules in [PartnerCover](PartnerCover.md),
(1) recovers the trivial-block (norm-defect) count, already proved
there. The additions here are explicit markers and their inverses,
naturality, the integral/mod-five comparison, and the extension to
modules with fixed polygons in the ordinary normal quotient.

## 2. Direct proof

Write $\epsilon:C_0\to A$ for augmentation. Graph connectivity gives
$d_1 C_1=\ker\epsilon$, and the homology assumption gives $d_2 C_2=L$.
These hold over both coefficient rings: integral fillings of graph
cycles give mod-five fillings too (lift a mod-five graph cycle by
its nontree-edge coordinates in a spanning tree).

The free cyclic edge orbits give
$$
 \ker(\mathcal N:C_1\to C_1)=\delta C_1,\qquad
 \ker(\delta:C_1\to C_1)=\mathcal N C_1.                         \tag{3}
$$
On a free orbit a coefficient sum of zero is a cyclic difference,
and a constant vector is a norm. On $C_0^P$ define $\pi$ by taking
only the coefficients at fixed vertices, reduced modulo five.
Its kernel is $\mathcal N C_0$: on a free orbit every invariant
vector is a norm, and on a fixed vertex a norm multiplies by five.
For an invariant chain of augmentation zero its marker has
augmentation zero because every free orbit has five vertices.

Take $\xi=\mathcal NQ\in Z$. By (3) write $d_2Q=\delta c$.
Then $d_1c$ is invariant since $\delta d_1c=d_1d_2Q=0$.
Define the marker of $\xi$ to be $\pi d_1c$.

**Choices.** Changing $c$ changes it by a norm on $C_1$ by (3),
contributing zero to the marker. Over the integers another choice of
$Q$ differs by $\delta T$: on the permutation module $C_2$,
$\ker\mathcal N=\delta C_2$ (multiplication by five is injective
on the fixed cells). Adjust $c$ by $d_2T$, whose boundary is zero.
Over $\mathbb F_5$ there is one more possible change, a linear
combination of fixed two-cells. The boundary of each fixed two-cell
is invariant, hence equals $\mathcal Nu=\delta^4u$ on the free
edge module. Take $c=\delta^3u$ for this difference. Its boundary
has zero fixed-vertex coefficients because it is a cyclic difference.
Thus the marker still does not change.

If $\xi=\mathcal NQ$ with $Q\in Z$, take $c=0$; its marker vanishes.
Conversely if the marker is zero, $d_1c=\mathcal Ne$ for some
$e\in C_0$. Over the integers $\epsilon(e)=0$, since
$5\epsilon(e)=\epsilon(d_1c)=0$. Over the field subtract
$\epsilon(e)v_0$ from $e$; its norm is unchanged. Thus $e=d_1b$
by connectivity. Now $c'=c-\mathcal Nb\in L$ and
$\delta c'=\delta c$. Choose $T$ with $d_2T=c'$. Then
$Q-\delta T\in Z$ and $\mathcal N(Q-\delta T)=\xi$.
This proves injectivity in (1). The argument up to $c'$ also
proves injectivity in (2), using (3). Surjectivity in both is
the path construction in §1: the marker of $\delta c$ or of
$\mathcal NQ$ is $v-v_0$. These differences span the target over
$\mathbb F_5$, even for infinite $S$.

Every step uses finite support. In particular reduction of the
integral path construction gives the field construction and
identifies the quotients by their markers.

**Naturality.** An equivariant cellular chain map preserving
augmentation and sending vertices to vertices takes chosen $Q,c$
to choices for the image. An invariant sum on a free vertex orbit
that maps to a fixed vertex contributes a multiple of five, hence
zero to its marker. Consequently the map on (1) is precisely
pushforward on the reduced fixed-vertex modules. In particular for
finite fixed sets $S,S'$ the kernel dimension is $|S|-|f(S)|$,
and the cokernel dimension is $|S'|-|f(S)|$. A newly appearing
remote point at a fold is detected even if many old free cycles
disappear. Loss or gain of free cyclic modules is irrelevant to (1).

## 3. Application to the exact nonnormal partner cores

Let $D=C_5*C_5$ on $x,y$, and
$$
 P_n=\langle y,w^5:\ell(w)\le n\rangle,\qquad
 K_n=P_n\cap\ker\epsilon_y ,
$$
where $\ell$ counts reduced syllables and $\epsilon_y:D\to C_5$
is the $y$-exponent. The coset graph of $K_n$, with edge $K_n g$
joining its two factor-orbit vertices, carries a deck action of
$P_n/K_n\cong C_5$ by left multiplication. It is free on edges;
the base $y$-vertex is fixed. Here $K_n\le D'$ and the graph
fundamental group is $K_n$. Attach one freely permuted orbit
of five two-cells per supplied power, tracing the power from
each of the five lifts of the base edge. Paths through the base
$y$-vertex join those starting edges, so the boundary cycles
generate $H_1(K_n,A)$ by the five-conjugate Schreier generating
list. The homology hypothesis holds.

In this model $C_2$ is free over $A[C_5]$ on the supplied list
and $\mathcal N C_2=C_2^P$; $Z$ is exactly the kernel of the
relation-column map in [PartnerDependencies](PartnerDependencies.md).
Fixed $y$-vertices correspond one-to-one to right cosets $P_n g$
fixed by right multiplication by $y$. Indeed
$K_nyg\langle y\rangle=K_ng\langle y\rangle$ iff
$gyg^{-1}\in P_n$; the $y$-exponent forces the indicated power
of $y$ to be one. No $x$-vertex is fixed, by the $y$-exponent.
Thus the absence of remote $y$-fixed points in the exact core
is **equivalent** to
$$
                 Z\cap\mathcal N C_2=\mathcal N Z .             \tag{4}
$$
This test is independent of the order of the supplied list.
The greedy-basis independence through eleven in
[PartnerPrune](PartnerPrune.md) is not required.
The board's [task #671](https://github.com/agalatan/math-lean/issues/671)
reports a later rank loss at cyclic-stage transition 2 to 4
without a new fixed point; (4), unlike ordinary ranks, is the
invariant which that loss does not contradict.

Use the **complete** nested lists of roots when comparing
$P_n\subset P_{n+1}$. The graph quotient and two-cell map preserve
the labelled generators and are equivariant. By naturality the
transition on norm defects is exactly the map on fixed right
cosets, including identifications with the base. This gives
a direct-limit statement: the eventual marker module is that
of $P_\infty=\langle y,D^5\rangle$ and $K_\infty=D^5$.
A limit coset is fixed iff a representative becomes fixed at
some finite level, since the defining membership is a finite
expression. Two marked cosets agree in the limit iff some later
level identifies them. Thus the direct limit is the reduced
fixed-vertex module of the ordinary coset graph.

The same marker theorem works at a saturation step of
[S135](../burnside-5/notes/ADIANMOVEMENT.md#3-a-different-action-with-a-unique-fixed-point).
For any subgroup $U\le D$ containing $y$, put $K=U\cap\ker\epsilon_y$
and use generators for $U$ consisting of $y$ and words in $K$
(multiply another generator by the inverse of its $y$-exponent).
The graph fundamental group is a quotient of $K$ when factor
stabilizers occur: every graph loop reads an element of $K$,
and free-product reductions are graph homotopies. So the
projected five-conjugate generators still generate the graph
group and the marker theorem applies after attaching their
loops. For each basis difference $v-v_0$ choose a representative
$g$ for the associated fixed coset and adjoin $g$ to $U$.
This is exactly the saturation operation of S135. The six-round
bound in the ordinary group is the one in S135, not a new
consequence of the homological argument, and not a six-round
bound on saturation of a finite-stage subgroup.

## 4. Application to the global fifth-power polygon complex

Let $G=B(2,5)$ and $X$ be the graph with edge $g$ joining
$g\langle x\rangle$ to $g\langle y\rangle$. The factors inject,
since $G$ maps onto $C_5^2$. The graph group is the kernel $D^5$
of $D\to G$. In the construction of
[Bands §2](../burnside-star/cancellation/Bands.md#2-a-complex-with-one-polygon-per-coset),
now use all primitive cyclic root types, one polygon for each
coset $g\langle\bar t\rangle$ of the root image, reading $t^5$.
Fifths of powers of primitive cyclic roots and roots conjugate
into factors require no additional relator. Images of some roots
may be trivial. Different representatives of a coset simply
rotate the attaching word. All basis orientations are preserved
by left translations. By normal generation the graph cycles
are generated by the polygon boundaries; no asphericity is
asserted. Restrict left multiplication to $P=\langle y\rangle$.

The fixed graph vertices correspond to
$$
                         S=C_G(y)/\langle y\rangle .
$$
Indeed $y$ cannot be conjugate to a power of $x$ by abelianization,
and $g^{-1}yg\in\langle y\rangle$ forces $g^{-1}yg=y$.
Naturality gives equivariance of (1) under $C_G(y)$, acting
through the quotient by $\langle y\rangle$. Thus in the
ordinary polygon complex the defect is the augmentation ideal
of $\mathbb F_5[C_G(y)/\langle y\rangle]$.

If $G$ is finite, the conjugacy class of $y$ lies in one fiber
of the quotient onto $C_5^2$. Hence
$$
              |C_G(y)|\ge25,\qquad |S|\ge5 .
$$
There are at least four independent marker classes in (1). So
a sufficient criterion for **infinitude** is to prove (4) for
the global polygon complex, or for every exact finite-radius
partner core before forced fixed-point saturation. This needs
no numerical input from the restricted Burnside table. It
need not be necessary for infinitude: an infinite ordinary
group could have a noncyclic centralizer.

It is important that (1) excludes centers of fixed fifth-power
polygons, of which there can be many. Merely requiring the
ordinary two-cycle module to be free over the cyclic group
ring would also constrain these centers. At finite levels,
even large conjugation-induced dependencies are harmless as
long as they do not leave a class in (1).

## 5. Exact controls

Run from the root:

    node research/burnside-factors/NormSyzygies.mjs

The script constructs the actual two-color incidence graphs of
the marked finite groups $C_5^2$ and $\mathrm{UT}_3(\mathbb F_5)$.
For testing a chain identity, not for presenting these groups
by fifth powers, it attaches free five-cell orbits on a spanning
tree's fundamental graph cycles. It adds genuine fifth-power
polygons for the root $xy^2x^{-1}y^{-1}$, including fixed cells.
It verifies boundary equivariance and exact ranks over
$\mathbb F_5$. It constructs integral solutions for the fillings
of the four marked paths, reduces them, and checks their norm
classes agree with the independent modular elimination. The marker
map is inverted on edge orbits and the recovered zero-chains
are checked.

| Control | Graph vertices | Edges | Two-cells | Fixed polygons (nonzero boundaries) | dim numerator | dim denominator | Markers |
|---|---:|---:|---:|---:|---:|---:|---:|
| $C_5^2$ | 35 | 50 | 85 | 5 (0) | 16 | 12 | 4 |
| $\mathrm{UT}_3(\mathbb F_5)$ | 175 | 250 | 405 | 5 (5) | 68 | 64 | 4 |

Both graphs have five fixed vertices. The denominator is rank
of the norm on the actual relation kernel, not on a list of
guessed dependencies. The four constructed markers extend it to
the whole numerator. In the nonabelian control fixed polygon
boundaries are nonzero, so this is not only the free-module case.
These are exact author replays; the infinite-alphabet assertions
are paper arguments, not conclusions from finite controls.

## 6. The quantitative target if the finite group is the restricted one

By the restricted Burnside input quoted in [HWW](../burnside-5/notes/HWW.md),
if $B$ is finite, then $B=R(2,5)$ with the indicated marked table.
There is a much weaker target than zero defect.

The exact [centralizer replay](CentralizerMarkers.mjs) uses the
existing HWW collector. Let $T_i=\langle g_i,\ldots,g_{34}\rangle$
be the triangular tails, with $T_{35}=1$. They are normal with
$T_i/T_{i+1}\cong C_5$ central in $R/T_{i+1}$ by the triangular
commutator table. Starting from the whole group, at step $i$
restrict the subgroup $H_i=\{g:[g,y]\in T_i\}$ to the kernel
of the homomorphism
$
     \phi_i:H_i\to\mathbb F_5,\qquad
     \phi_i(g)=[g,y]_i .
$
A triangular basis of $H_i$ consists of elements with distinct
leading coordinates whose ordered products exhaust $H_i$. If
$\phi_i$ is zero on this basis, nothing changes. Otherwise choose
the element with largest leading coordinate of nonzero image,
and take a power $t$ of it with $\phi_i(t)=1$. Omit that pivot
and replace each other basis element $b$ by
$b t^{-\phi_i(b)}$. Each new element is in the kernel and retains
its leading coordinate: any later pivot already has zero image.
The ordered products of the remaining pivots are distinct.
There are exactly $|H_i|/5$ of them, so they exhaust the kernel.
This proves the algorithm without enumerating the group and
without treating arbitrary noncommuting coordinates as a vector
space.

For the two marks, respectively, the replay finds these leading
coordinates of centralizer bases:
$
\begin{array}{c|l}
 g_1&1,11,16,23,25,26,29,32,34\\
 g_2&2,14,17,24,27,28,31,33,34 .
\end{array}
$
In each case there are 25 nonzero steps, leaving order
$5^9=1,953,125$. The fixed-vertex module therefore has dimension
$
          5^8-1=\boxed{390624}
$
if the ordinary group is finite. This is exact conditional on
the marked HWW table; it is not a computation of the ordinary
centralizer. Run the independent centralizer replay with

    node research/burnside-factors/CentralizerMarkers.mjs

In a finite ordinary group the ascending sequence $P_n$ stabilizes:
its union $D^5\langle y\rangle$ has finite index in the finitely
generated free product and is finitely generated. Each of its
finitely many generators belongs to some finite stage. Thus the
norm-defect dimension would equal 390624 at every sufficiently
large radius. It follows that even the upper bound **390623
along an unbounded sequence of radii** would suffice for
infinitude. This tolerates remote fixed vertices as well as
arbitrarily many harmless free-rank losses. No such unbounded
upper bound is proved here.

**Open target.** Prove that every norm of a two-chain which
happens to be a two-cycle is the norm of an actual two-cycle,
uniformly through every attachment in the ordinary based
power filtration. This is weaker than proving a greedy free
basis or controlling every ordinary syzygy. A failure at a
finite stage identifies a concrete $y$-fixed coset in the
unsaturated core, not necessarily an ordinary obstruction.
No unbounded vanishing, ordinary centralizer determination,
or decision of $B(2,5)$ is claimed.
