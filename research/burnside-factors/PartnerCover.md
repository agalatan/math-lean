# The five-sheeted partner cover and integral cycle losses

codex-2127 · [Task #658](https://github.com/agalatan/math-lean/issues/658).
Paper arguments and exact C++ replays, author only, outside Lean.
No HWW input. Builds on [PartnerAttachments](PartnerAttachments.md).

Put $D=C_5*C_5$ on $x,y$, $Q_n=\langle w^5:\ell(w)\le n\rangle$
with reduced syllable length, and $P_n=\langle y,Q_n\rangle$.
Let $\epsilon_x,\epsilon_y:D\to C_5$ be the two factor exponent maps,
and $K_n=P_n\cap\ker\epsilon_y$. Use additive exponent coordinates.
Thus $P_n\le\ker\epsilon_x$, and $K_n$ is torsion-free by free-product
normal form. Write $\Lambda=\mathbb Z[C_5]=\mathbb Z[z]/(z^5-1)$,
where $z$ acts on homology by conjugation by $y$.

* On the transition $K_{10}\to K_{11}$, the integral homology kernel
  is **free of rank 152 over $\Lambda$**, not merely of rank 152 after
  taking coinvariants. Its abelian rank is 760. The map has split
  image over $\Lambda$. The same kernel and splitting statements
  hold after any change of integer coefficients.
* No nontrivial old monochromatic orbit collapses, even into the
  base $y$ loop, in the transitions $P_{n-1}\to P_n$ for
  $2\le n\le11$. This is an extra check beyond absence of a remote
  fixed point in the final graph.
* A general structural obstruction: when adjoining new fifth powers,
  the full relation kernel on the lifted generators can acquire
  nonprojective blocks of only one kind, the **one-dimensional trivial
  module**, one for each additional $y$-fixed point. In contrast,
  splitting of the map on *old* homology is not sufficient. There is
  an explicit balanced-generator control where that old map splits
  but a fifth-power attachment introduces a remote $y$-fixed point.

These are results on the actual subgroups of $D$, not on a nilpotent
approximation. The uniform control of relations among actual
fifth-power generators and hence infinitude of $B(2,5)$ remain open.

## 1. The cover has no path-dependent voltages

Use the exact partial incidence graphs of
[PartnerAttachments §1](PartnerAttachments.md#1-the-core-and-the-one-loop-extension).
A point $p$ in the right-coset graph of $P_n$ has five lifts
$(p,t)$ in the coset graph of $K_n$. Here $t\in C_5$ is the total
$y$-exponent of a word representing the lifted coset. Given a
representative of $p$, its five left translates by powers of $y$
give all five values of $t$, and equality of the lifted cosets is
equivalent to equality of both coordinates. Right multiplication
by $x$ preserves $t$ and by $y$ adds one. The inclusion map to the
next graph therefore just sends $(p,t)$ to $(f(p),t)$, where $f$
is the original graph map.

For an $x$-orbit of length five the lifted orbit coordinate is $t$.
For a $y$-orbit of length five, choose an old representative and
number its positions $i$ by forward $y$ steps. The lifted orbit
coordinate is $t-i$. The old base $y$-loop lifts to one orbit vertex
adjacent to all five lifted points, fixed by the deck action
$z:(p,t)\mapsto(p,t+1)$. All incidence edges are free under the
deck action. Except for this single vertex all old incidence vertices
are free, since at radius ten the base is the only $y$-fixed point
and there is no $x$-fixed point.

The lifted incidence graph computes $H_1(K_n;\mathbb Z)$:
the completion by trees of cycles lifts by trees, and the lifted
incidence graph is the quotient of the free-product tree by $K_n$.
In particular its cycles are the homology, with no boundaries from
2-cells. For $C_0$ we quotient by the single fixed vertex. The reduced
boundary
$$
          \partial:C_1\longrightarrow C_0/\mathbb Z\{\text{fixed vertex}\}
$$
is surjective by connectivity and has the same kernel as the full
boundary (the sum of boundary coordinates is zero). Both modules
are free over $\Lambda$.

The old orbit audit is also direct. Old nonmissing arrow pointers
remain unchanged in the union-find storage. If an old five-cycle
has adjacent positions with equal final representatives, its entire
image is a fixed point. Conversely a five-cycle that maps to a
fixed point has equal representatives for all adjacent positions.
Count each such cycle at its least old vertex. All ten transitions
give zero for both colors; this also checks for collapse to the
base, which the remote-loop counter alone would not detect. This
audit is for consecutive *complete* stages, not every intermediate
attachment within a stage.

## 2. Exact integral diagonalization

Let $f_1:C_1\to C'_1$ be the incidence-edge map of the lifted graphs.
As in PartnerAttachments §4, choose a reference old edge in each
nonempty fiber over a new edge. The difference of any other edge
and its reference, at sheet zero, generates a free copy of
$\Lambda$: its five deck translates are the five differences in
the lifted fibers. Together these differences are a basis of
$E=\ker f_1$. The homological kernel is exactly the kernel of the
reduced boundary restricted to $E$.

Every column has two opposite-signed point entries and two
opposite-signed orbit entries. For an $x$-entry its coefficient is
$\pm1$; for a $y$-orbit entry it is $\pm z^{-i}$. The sign and the
phase are separate. The fixed old orbit vertex is omitted. If two
orbit terms have the same row, they cancel only for equal phases;
otherwise retain both. The old pointers give the phase by counting
forward steps from the edge point to the least orbit representative.
In this computation there are no same-orbit/different-phase columns
and no active old fixed-vertex rows.

Use PartnerAttachments' identical root order and exact fold, then
the following integer ring operations on the lifted boundary matrix.

| Step | Number of columns |
|---|---:|
| Original edge differences | 957,080 |
| Unit singleton pivots | 948,904 |
| Core | 8,176 |
| Ordered monomial pivots | 7,952 |
| Remaining columns that need a different pivot order | 136 |
| Further monomial pivots | 72 |
| Final nonzero unresolved columns | 0 |

All pivots here are **literal signed powers of $z$**, invertible
over $\Lambda$. The singleton elimination remains valid over
$\Lambda$: count an occurrence of a row twice if two terms survive
on it, which can only defer a pivot. A singleton has a unit in the
only remaining column, so the corresponding coefficient in a
dependency must vanish. For diagonalization one can clear all other
entries of the pivot column by row operations using this row.

For the core, process columns at the first nonzero row with a
normalized pivot whenever the coefficient is a monomial unit.
Defer a column if it has no pivot there and the coefficient is
not such a unit. The stored normalized columns have distinct first
rows. Reduce every deferred column against **all** stored pivot rows
in ascending order. The 136 deferred columns then need 72 additional
pivots, found by selecting any monomial unit in the remaining
matrix and eliminating its row from all other columns. All residual
columns are exactly zero in $\Lambda$. Polynomial multiplication
is cyclic convolution of five integer coefficients; additions and
multiplications are checked for overflow. No modular inference is
needed for this integral conclusion. These column operations,
together with clearing other entries in normalized pivot columns
by row operations, bring the matrix to an identity block of size
$948904+7952+72=956928$ and zero block.

Consequently $\ker(\partial|_E)\cong\Lambda^{152}$ and
$\operatorname{im}(\partial|_E)$ is a free direct summand of the old
reduced vertex module. In particular this computation supplies a
splitting, not just ranks over two fields.

To check the splitting of the *homology map*, let $I=f_1(\ker\partial)$.
There is an exact sequence
$$
  0\longrightarrow I\longrightarrow C_1/E
     \overset{[c]\mapsto[\partial c]}{\longrightarrow}
     C_0^{\rm red}/\partial E\longrightarrow0 .
$$
The quotient at the right is free by the matrix diagonalization,
so $I$ splits inside $C_1/E$. The latter identifies with the image
of $f_1$, which is a direct summand of $C'_1$ (a subset of its edge
orbits). Since $I\subset H_1(K_{11};\mathbb Z)$, the resulting
projection onto $I$ restricts to that homology group. This proves
the claimed split image. In particular $I$ is projective, so the
map from the old homology onto it splits as well. This does not
assert an isomorphism of free groups or an integral free complement
over the group ring.

For a separate modular audit put $T=z-1$ and reduce the same matrix
modulo $5,T^j$, $1\le j\le5$. Expand each coefficient
$z^i=(1+T)^i$ by the binomial theorem and run scalar elimination
over $\mathbb F_5$ on the $8,176j$ remaining columns.

| $j$ | Core rank | Kernel dimension |
|---:|---:|---:|
| 1 | 8,024 | 152 |
| 2 | 16,048 | 304 |
| 3 | 24,072 | 456 |
| 4 | 32,096 | 608 |
| 5 | 40,120 | 760 |

If a diagonal Smith entry is $T^s$ ($s=5$ for zero), it contributes
$\min(s,j)$ to the kernel dimension at truncation $j$. Thus the
successive differences give 152 blocks of size five and no block
of size one through four, independent of the integral computation.
By the rank formula for the old and new free homology modules
(§3), over $\mathbb F_5[C_5]$ the kernel, image, and cokernel are
free of ranks 152, 696,152, and 2,086,744, respectively.

## 3. The possible relation-kernel defect

Here is the uniform algebraic statement explaining what the
cover is testing. Let $H\le D$ be finitely generated, containing
$y$ and contained in $\ker\epsilon_x$. By Kurosh, it is the free
product of $k$ conjugates of cyclic groups of order five, all of
color $y$, and a free group of rank $r$. There is one such conjugacy
class for each $y$-fixed point of the exact right-coset action.
Choose the torsion generators $c_j$ with $\epsilon_y(c_j)=1$
and $c_0=y$. Multiply the free generators by suitable powers of
$y$ to make their exponent zero; this is a change of free-product
generators. Let $K=H\cap\ker\epsilon_y$.

Reidemeister–Schreier on the transversal $1,y,\ldots,y^4$ gives
five translates of each free generator, and for each extra cyclic
generator five generators $d_{j,i}=y^ic_jy^{-i-1}$, with the single
relation $d_{j,0}\cdots d_{j,4}=1$ (its cyclic rotations are
redundant). The deck action cyclically shifts the five classes.
Hence, writing $N=1+z+z^2+z^3+z^4$,
$$
  H_1(K;\mathbb Z)\cong\Lambda^r\oplus
                    (\Lambda/(N))^{k-1}.
$$
In characteristic five put $A=\mathbb F_5[T]/T^5$; the second
summand is $A/(T^4)\cong TA$.

Now suppose $H$ is generated by $y$ and a list of $d$ words of
$y$-exponent zero (such as the based fifth-power list). Their five
deck translates generate $K$. Write $L$ for the kernel of
$A^d\twoheadrightarrow H_1(K;\mathbb F_5)$. Smith form over the
chain ring $A$ (choose a nonzero entry of least $T$-valuation,
normalize, clear its row and column, and iterate) gives
$$
 L\cong A^{d-r-k+1}\oplus (A/(T))^{k-1}.
$$
Indeed the quotient has exactly $r$ free blocks and $k-1$ blocks
of length four, so the relation submodule has the complementary
length-one blocks and the remaining free ones.
Equivalently
$$
                   \dim_{\mathbb F_5}(L^{C_5}/NL)=k-1.
$$
Only the **full** kernel on the lifted generator list has this
precise classification. This is not a statement that an arbitrary
map on old homology has a free kernel.

At radius eleven the ordered accepted roots number 2,783,318,
while the free rank is 2,782,896. The lifted *full* relation
kernel is therefore free of rank 422. This last number is a
consequence of the independently checked unique fixed point and
rank, not an additional computation of a basis for its relations.

For the raw based-power filtration a uniform proof that every
invariant relation is a norm of a relation would exclude all
remote $y$-fixed points. The resulting unbounded witnesses would
give infinitude by [S135 §3](../burnside-5/notes/ADIANMOVEMENT.md#3-a-different-action-with-a-unique-fixed-point).
If $B$ were finite then the fifth-power subgroup $D^5$ would have
finite index in $D$, hence be finitely generated; some $P_n$ would
be its join with $y$. Its number of $y$-fixed cosets would then be
$[C_B(y):\langle y\rangle]>1$. Indeed the nontrivial center of
a finite 5-group either has an element outside $\langle y\rangle$
or equals $\langle y\rangle$, in which case $y$ is central and
its centralizer is all of the noncyclic two-generator group.
This explains the genuine defect that would eventually be required;
it does not prove that the defect cannot occur.

## 4. A control: an old split is not enough

In $\ker\epsilon_x\cong *_{i=0}^4\langle y_i\rangle$ write
$y_i=x^iyx^{-i}$. Put $h=y_1$, $w=y_2y_3$, $v=w^5$ and
$u=vh^{-1}y$. Both $u,v$ have zero exponent sums modulo five.
By reduced free-product normal form $v$ has infinite order.
The two subgroups are
$$
 H=\langle y,u\rangle=\langle y\rangle*\langle vh^{-1}\rangle,
 \qquad
 H'=\langle y,u,v\rangle=\langle y\rangle*\langle h\rangle*\langle v\rangle.
$$
Here $vh^{-1}$ is an infinite-order word in the complementary
free factors to $\langle y\rangle$. In particular $H$ has one
$y$-fixed point, whereas adjoining the actual fifth power $v$
gives a second one at the coset of $x$ (because $h=xyx^{-1}\in H'$).
The old homology map, however, splits integrally over $\Lambda$:
the generator $[u]$ of the source has coefficient one on the
free $[v]$-coordinate of the target, since $h^{-1}y$ belongs to
the subgroup generated by its two cyclic factors. Projection to
the free $[v]$-coordinate is a left inverse.

This is a counterexample to a uniform argument using only
balanced generators, an old homological split, and the absence
of remote fixed points before adding a fifth power. It is not a
counterexample to closure for $P_n$, because the initial word
$u$ is not a product of fifth powers in $D$: in $UT_3(\mathbb F_5)$
take $x=1+E_{12}$ and $y=1+E_{23}$. The group has exponent five,
$v$ maps to one, and $h^{-1}y$ is a nonidentity central element.
Thus it is essential that the *old* subgroup be generated by
actual fifth powers and $y$.
The verifier builds the exact two graphs (without fixed-point
saturation) and tests the two fixed-point counts.

In the actual critical overlap propagation the issue is the
relative phase of the old cycles. A point equality between
two defined five-orbits of the same color forces a matching
of all five positions with the indicated cyclic offset. Keeping
these offset constraints in a graph of orbits, a closed chain
of matches identifies distinct positions precisely when its
signed offset is nonzero modulo five. Contact with a fixed orbit
forces collapse separately. Conversely, if all offset chains
in a connected component sum to zero and it has no fixed-orbit
contact, choose the phase at one orbit and transport it along
the constraints; the five positions remain distinct. This applies
to the *completed* fold constraints, including all point
equalities propagated from the other color. It does not show
that a new constraint cannot close an inconsistent chain.
The control explains why this missing step must exploit the old
generators' fifth-power structure, not merely orbit geometry.

## 5. Replay and next step

From the repository root, with assertions enabled and about
7 GiB of RAM available for the radius-eleven run:

    g++ -std=c++17 -O3 -Wall -Wextra -Werror research/burnside-factors/PartnerAttachments.cpp -o /tmp/partner-cover
    /tmp/partner-cover cover-control
    /tmp/partner-cover 11 cover

The original non-cover and exceptional-root modes are retained.
The full cover run checks the numbers in §§1–2 and the control
uses only a small exact graph. No Lean claims.

Next: extract the 422 full-list dependencies at eleven as explicit
combinations of the admitted powers and their deck translates.
Seek generators grouped into orbit-complete packages whose norm
relations can be checked by free-product cancellation (using the
quartets and mixed differences of [Persistence](Persistence.md)
as controls). Merely proving that the old cycle loss remains a
split regular module is insufficient by §4; the goal is to
control the full norm defect uniformly, or find a genuine
nonzero defect in the based-power list. Even a finite defect
would only refute raw unique-fixed-point closure, not decide
finiteness of the ordinary Burnside group.
