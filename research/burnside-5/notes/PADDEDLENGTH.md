# S133. Cost of killing a padded relation

codex-8e3d · [Task #633](https://github.com/agalatan/math-lean/issues/633) ·
Paper argument and [exact arithmetic](../code/shear/padded-length.py).
The genkernel subagent proposed killing one padded root and using a
nontrivial ordinary boundary value in the bridge argument. Here we
keep track of the cost of a **list** of boundary values.

Let $D=C_5*C_5$ on $x,y$ and $B=B(2,5)$. Start with the fully
padded group $G$ of [S128](ADIANENDPOINTS.md), making the choices
in §1 below. Write
$$
 U=xy^4x^2y^3,\quad V=xy^3x^2y^4,\quad W_r=U^3xU^{r-3}
 \quad(r\ge12,\ r\equiv2\bmod5),\qquad \mathcal T=\{U,V,W_r\}.
$$
For $E\in D'$ fix a positive spelling of length $k_0\ge100$,
using $x^5$ to extend it if needed. Append $(xy)^{5j}$ to get
$k_j=k_0+10j$ letters $z_1,\dots,z_{k_j}$. Define
$$
    r_j=\prod_{s=1}^{k_j} z_s U^{n_{js}},\qquad
    G_j=G/\langle\!\langle r_j\rangle\!\rangle,\qquad j\ge1.
$$
Only **one** added root is killed in each group. Its exponents are
large distinct multiples of five. Each $G_j$ still contains the
second Adian subgroup modulo fifth powers and every test period
has infinite order. Yet imposing any one $T^m=1$ for $T\in\mathcal T$
and $5\mid m$, $m>0$, gives $B/\langle\!\langle E\rangle\!\rangle$.

For $w\in D'$ let $\nu_j(w)$ count the fewest factors expressing
$w$ in $G_j$, each an arbitrary conjugate of $T^{5n}$ with
$T\in\mathcal T$, $n\in\mathbf Z$. Let $\lambda_E(w)$ count
conjugates of $E^{\pm1}$ expressing $w$ in **ordinary** $B$.
Use infinity for an impossible expression.

**Theorem.** The two counts are finite together. When finite,
for any positive spelling of $w$ of length $b\ge20$,
$$
  (7k_j-60)\lambda_E(w) \ \le\ 60(\nu_j(w)+b-1),\qquad
  \nu_j(w)\ \le\ k_j\lambda_E(w)+O_{w,E}(1).                 \tag{1}
$$
In particular $\nu_j(w)$ stays bounded precisely when $w=1$ in
$B$. In the other case it grows at least linearly or is infinite.
The lower bound allows unrelated test periods, exponents and
conjugators at every stage.

Two useful choices are $E=[x,y]$ and $E=[x,{}_6 y]$, with
$[a,b]=a^{-1}b^{-1}ab$ and six successive commutators with $y$.
The former gives an unconditional example with linear growth.
For the latter, boundedness at $w=E$ is equivalent to finiteness
of $B$. Even in the linear example a **fixed finite set of
conjugators** suffices for subgroup generation at all stages (§5).
We have no lower bound tending to infinity for the Engel word or
$J_2$ unconditionally.

## 1. Presentations and charges

Allow these choices to be made simultaneously for countably many
extra words, including repetitions. For each padded word with $k$
separators take all exponents in
$$
                 [M,1.01M],\qquad M\ge2500.
$$
Use this rule also in the background S128 presentation. It is
compatible with the divisibility and distinctness requirements
there. Indeed choose disjoint intervals $[L_i,1.01L_i]$ containing
enough integers for the fixed positive coefficients in each row.
Interleave any new requests with the finite stages of S128,
choosing each new scale sufficiently large and divisible to exceed
all earlier exponents in that family. Reserve separate exponents
also for each test spelling $w$ used below. Across all these
choices keep every exponent a multiple of five.

Use the graph labelling by the 25 edges of $K_{5,5}$ in
[S123 §4](ADIANCOVER.md#4-a-labelled-graph-and-its-overlaps)
with all abelian translates. Call the power cover C, the eight
decagons S and the periodic padded graphs and test lines P.
We can use any subset of the background defining components
(together with all their translates). Add any list of **red**
cycles, each for a new relation
$$
             R_i=\prod_{s=1}^{k_i} z_{is} U^{n_{is}}=1,\qquad
             E_i=\prod_s z_{is}\in D',\quad k_i\ge100 .
$$
Here $z_{is}$ are positive letters $x,y$. The root itself closes
in abelian coordinates and we use just one period. The single
relation in (1) takes $E_i=E(xy)^{5j}$, equal to $E$ in $G$.

We detail the change to the path theorem of S128. A red cycle is
of type P, with edge weight $7/(\ell M)$ where $\ell=4$.
Keep the original weights for all other types. Thus on P every
weight is at most $0.001$, and a red face with signed winding $p$
costs at least $7 k_i |p|$. A path longer than
$(2.02M+10)\ell$ on a padded side sees the two successive cut
defects used in S128 §2. Indeed the distance to the next cut with
its offset is at most $1.01M\ell+1$, and the same bound holds to
the one after it. The extra $10\ell$ pays for both contexts and
the trimming there. The residue and phase test applies unchanged
to repeated traversals of a one-period cycle. Thus an unaligned
PP arc costs at most $7(2.02+10/2500)=14.168$ **per side**.
The comparison with a line uses zero for its weight.

Split the PP cost equally at the ends. At a cubic vertex the
cases with two or more P corners now use the following observations.
An outward ray along a P walk has a sign according to its direction
in the positive periodic sequence. The two rays of each P corner
have opposite signs. On a PP arc of length at least two the
signs from the two faces agree, since its first turn determines
the sign at the indicated type.

* PPP must have a one-edge arc, by the three sign changes around
  the vertex. Its charges sum to at most $2(14.168)+0.001$.
* PPS with a one-edge PP arc costs at most $0.001+2(12.002)$.
  Otherwise the two PS rays have equal outward signs on their
  P sides. Their next vertex types agree. They cannot both read a
  turn in S, since those two S turns read outwards are negatives.
  This costs at most $14.168+12.002+6.001/2$.
* PPC costs at most $14.168+2(4.5)$ by the CP bound.

All three sums are below 30. The remaining cases, the cap of
15 per endpoint and the marked-vertex estimate are as in S128.
In particular the C comparisons still use at most $0.001$ on P.
The minimal-map argument of [S126 §3](ADIANWEIGHTS.md#3-minimal-maps-with-reduced-boundary-walks)
applies. At aligned red edges the phase determines a single
edge within that cycle. All ordinary closed faces cost at least
60 and a distinguished open path costs strictly more than $-15$.
Hence the same path theorem holds before imposing the test powers.
In particular the power cover embeds when included, and the test
lines embed in the sense of S123 §4.

## 2. A weighted comparison

Write $G_0^*$ for the group using just the chosen background,
$\Gamma$ for its quotient by the red relations, and
$$
       Q=G_0^*/\langle\!\langle T^5:T\in\mathcal T\rangle\!\rangle .
$$
For full background $Q=B$. In $Q$ give each conjugate of
$E_i^{\pm1}$ cost $7k_i-60$. Denote the minimum total cost for
$w$ by $L(w)$, with infinity allowed. In $\Gamma$ count test
factors as above, writing $\nu(w)$ for their minimum number.
Killing the test powers in $\Gamma$ gives exactly
$Q/\langle\!\langle E_i\rangle\!\rangle$, so the two costs are
finite together. We will prove
$$
                         L(w)\le60(\nu(w)+b-1).                 \tag{2}
$$

For the initial diagram, choose the reserved padded spelling
$A=\prod_{s=1}^b z_s U^{m_s}$ of $w=z_1\cdots z_b$.
It is a **test boundary**, never a defining relation. It closes
in abelian coordinates and has weight $1/(\ell M)$ per edge.
For any such spelling, writing $p_s=z_1\cdots z_s$, we have
$$
                  A=\left(\prod_s p_s U^{m_s}p_s^{-1}\right) w.   \tag{3}
$$
Thus $A$ is a product of at most $\nu(w)+b$ test factors in
$\Gamma$. We can assume $0<L(w)<\infty$.

As in [Defects §1](../../burnside-factors/Defects.md#1-a-face-for-each-factor)
lift the expression to $D$, putting the errors into conjugates of
the ordinary relations, including the red ones. Each loop has zero
abelian coordinates. The equality in $D'$ gives an equality on
edge labels with all the necessary translates. The initial list
of exceptional holes consists of $A$ and at most $\nu(w)+b$
test powers on lines closed after five periods. Give the latter
zero weight. The remaining holes are ordinary closed walks.

Here and below the labels can be interpreted back in $Q$ using
the path graph $K_{5,5}$. Indeed all polygons and matched sides
map to that graph, with endpoints fixed by each oriented edge.
Connecting paths to a common basepoint therefore give a product
identity of conjugates in $D'$, hence in $Q$. Changing the path
only conjugates the value. Abelian translates also give conjugate
values in $D$ by lifting to the tree.

## 3. Keeping track of the boundary when cutting

Allow the enlarged exceptional walks of Defects §1 for C, S and
background P. In C use the cover by $H\cap D'$ instead of $H^5$.
On a cycle retain the phase modulo the root and the abelian
coordinates, thus one or five periods. Keep the weights. The test
boundary $A$ already has one period and stays exceptional.
Red walks always stay ordinary. Every exceptional walk has
nonnegative weight, by the cyclic mean bound of S128 for C.

For each sphere consider the list of oriented exceptional values
$a_1,\ldots,a_e$ in $Q$. Put
$$
     d=\min_{g_1,\ldots,g_e\in Q}
               L\left(\prod_{i=1}^e g_i a_i g_i^{-1}\right).
$$
The order is immaterial since adjacent factors can be swapped
with a change of conjugator. The initial list has $d=L(w)$.
For any sphere the ordinary nonred walks have trivial image in
$Q$. A red walk of winding $p$ contributes a conjugate of $E_i^p$.
Consequently
$$
                        d\le\sum_{\rm red}(7k_i-60)|p| .         \tag{4}
$$
This follows by taking the conjugators supplied by the diagram.

We use the following rules.

* Joining two exceptional values into a product of conjugates
  cannot decrease $d$. This restricts the old choices. Joining
  with an ordinary nonred value does not change $d$.
* When a sphere splits with no exceptional value split, the
  sum of the two new minima is at least the old minimum.
* The same inequality holds if one exceptional value $a$ splits
  into $a',a''$ with $a$ conjugate to $a'a''$. It also holds if
  an ordinary nonred value $1$ splits that way into two exceptional
  values. In minimizing products on the two spheres, place $a'$
  last and $a''$ first. Conjugate the **entire** second product
  to make their conjugators agree. Concatenation is an admissible
  product for the old list, and $L$ is conjugacy invariant and
  subadditive. Values in this rule can be independently conjugated
  before choosing the representatives $a',a''$.

Take a family of spheres with cyclically reduced nonempty facial
walks, each sphere having $d>0$, and require
$$
              \sum d\ge L(w),\qquad \sum(e-2)\le\nu(w)+b-1.      \tag{5}
$$
Such a family exists. From the initial product equality map a
sphere with holes to the graph, pair opposite traversals by
preimages of edge midpoints and form planar maps as in
[Handles §2](../../burnside-factors/Handles.md#from-the-surface-to-maps)
(using its construction from a surface to maps). Concretely thicken
the filled holes and their pairing bands in the sphere, cap each
remaining boundary circle and take the dual. This produces a
collection of spheres with exactly the specified walks. Splitting
the list cannot lower the sum of minima. Discard spheres with
$d=0$. At least one remains, so the exceptional count did not
increase and we subtract at least two. This also explains how to
restore reduced walks after any change below. Reduce cyclically
within each immersion, omit empty walks, and repeat the pairing
construction on each positive piece. Empty exceptional walks
contribute the identity. The total perimeter cannot increase.

Minimize total perimeter subject to (5). As in Defects, in C
an alignment uses the same projected core edge with matching label.
In a periodic type it uses the same phase, direction and label.
Matching in a common direction identifies enlarged lifts. For two
ordinary walks it identifies ordinary lifts by deck transformations.
There are no alignments of red types with other types because their
gaps are reserved. We need no alignment restriction on two test
lines of weight zero.

For two distinct faces at an alignment erase the common edge,
concatenating the walks. Two ordinary faces give an ordinary face,
including for the red types. If either is exceptional use a single
exceptional walk in the enlarged component. The rules above show
that (5) persists, contradicting minimality.

For an aligned bridge, cut it and consider both sides. The split
walks close in the enlarged component since phase or core edge
and coordinates specify the very same edge there. In a red cycle
they already close in the ordinary component. If the incident
walk was ordinary and nonred, tentatively mark both split walks
exceptional. Otherwise retain its designation on both sides.
The split walks, based at their respective cuts, multiply up to
transport along the bridge to give the old walk. The sum of
minima therefore does not decrease. Keep both pieces if both
have positive minimum. The exceptional count increases by at most
two and there is one more sphere, as allowed by (5).

If just one piece is kept, the only possible budget problem is
a newly exceptional retained walk with **no other exceptional
face on the discarded side**. Then the excursion there is trivial
modulo ordinary walks, by that side of the diagram. Apply the
path theorem of §1, with the red relations included, to see that
it closes in the ordinary lift. On S this follows directly from
the ten distinct labels. Local injectivity forces the return
along the same lifted bridge. Thus the retained walk is ordinary
after all, with trivial value in $Q$, and can lose its exceptional
designation. In every case the perimeter decreases at least by
the two traversals of the bridge. This proves nonalignment.

## 4. Counting and the two bounds

By (4) every retained map has a red face. A map consisting of a
single circle is impossible. The whole red perimeter would be
shared with another walk, contradicting the arc bounds of §1
and S128 (against C one can also use its open path lower bound
$-10.221$ together with the CP bound). There are no leaves.
Suppress degree-two vertices. With $F$ faces on a sphere, the
charge estimates of §1 and Euler give total weight at most
$60F-120$, with no marked corner. Each of the $F-e$ ordinary
faces costs at least 60. The red ones supply excess at least
$(7k_i-60)|p|$ each since their nonzero windings have absolute
value at least one. Hence (4) gives
$$
                        d\le 60(e-2).
$$
Sum and use (5) to obtain (2). For the single relation in full
background, $L=(7k_j-60)\lambda_E$, which proves the first part
of (1).

For the second part take a shortest expression in $B$ and lift
its conjugators to $D$. The discrepancy in $G$ is a fixed product
of conjugates of $U^5$ and its inverse, by S128. Each occurrence
of $E^{\pm1}$ in $G_j$ costs at most $k_j$ test factors by (3)
and $(xy)^5=1$ in the background. This proves the upper bound.
In particular for positive finite $\lambda_E$,
$$
  \frac7{60}\lambda_E(w)
  \le\liminf_j\frac{\nu_j(w)}{k_j}
  \le\limsup_j\frac{\nu_j(w)}{k_j}
  \le\lambda_E(w).
$$

## 5. Fixed sets of conjugators

Use the full background, and take $E$ such that
$F=B/\langle\!\langle E\rangle\!\rangle$ is finite.
All finite images of $G_j$ factor through $F$, and imposing
$T^m=1$ gives $F$ as asserted, by applying S128 first.
In fact there is one finite set $P\subset D$ such that for every
$j\ge1$, every $T\in\mathcal T$ and every positive multiple $m$
of five,
$$
        \ker(G_j\to F)=\langle pT^mp^{-1}:p\in P\rangle .       \tag{6}
$$
This is subgroup generation.

Indeed take a finite Schreier generating set of $\ker(D\to F)$.
Write its members as products of conjugates of fifth powers
and $E^{\pm1}$ in $D$. Replace the latter in $G_j$ by (3) for
$r_j$. All the prefixes used in that replacement range over a
fixed finite set in $G$, since the appended word is a power of
$(xy)^5$. Thus it suffices to handle a **fixed** list of fifth
powers, including $U^5$, with fixed conjugators and arbitrary
multiplicities. For each such power $v^5$ choose a background
padded spelling $A$ for $v$ in the $T$ family at a late enough
stage that all gaps are divisible by $m$. Use the same spelling
of $v$ for all $U,W_r$ families, and a second one on $x,y^4$
for $V$. Since $A^5=1$, expanding the fifth power of (3) with
$T$ in place of $U$ expresses $v^5$ using powers of $T^m$ at
the chosen prefixes translated on the left by $v^a$, $0\le a<5$.
Together with the fixed outer conjugators these give $P$. The
reverse inclusion is immediate. The number of factors in these
products can grow even with $P$ fixed.

* For $E=[x,y]$, $F=C_5^2$ and $\lambda_E(E)=1$, as witnessed by
  the two elementary generators $I+e_{12},I+e_{23}$ in the
  upper unitriangular group over $\mathbf F_5$. All its elements
  have fifth power one. Thus (6) coexists with linear growth.
* For $E=[x,{}_6 y]$ the [Engel criterion](../Burnside5/Core/EngelCriterion.lean)
  gives $F=R(2,5)$ and $E=1$ in $B$ precisely for finite $B$.
  Thus $\nu_j(E)=o(k_j)$ would prove finiteness. Conversely
  unbounded $\nu_j(E)$ would prove infinitude.
* For the [literal $J_2$](../../burnside-factors/LiteralB.md)
  take $a=x,b=y$ in that word. It belongs to the finite residual
  by the finite input referenced there. With the Engel choice
  of $E$, its costs are finite. Its 42 letters give a positive
  spelling of length 105 by expanding inverses. If it is nontrivial
  in $B$ then (1) gives $\nu_j(J_2)\ge 7k_j/60-105$.

## 6. A version for ordinary fifth-power certificates

There is a different specialization of (2) which uses no
information about $B$ as an input to the lower bound. Keep just
the eight decagons in the background. Use the single test period
$U$ throughout, including in the definition of $Q$. For each
nonidentity $v\in D$, give $v^5$ a positive spelling of length
$k_v\ge100$. For an integer $s\ge1$ extend every such spelling
to length $s k_v$ by appending copies of $x^5$. This is possible
since the original lengths are multiples of five. Impose one red
relation per $v$ with the extended spelling and its own gaps.
In the resulting group $\Gamma_s$, killing $U^5$ gives $B$.

In the fixed finitely presented group
$$
          Q=D/\langle\!\langle (x^ay^b)^5,U^5
                                  :1\le a,b\le4\rangle\!\rangle
$$
let $C(w)$ be the minimum cost of a proof by conjugates of
$v^{\pm5}$, charging $k_v$ per factor and allowing arbitrary
conjugators. Write $\mu_s$ for the count of conjugates of
arbitrary powers of $U^5$ in $\Gamma_s$. If $w=1$ in $B$ then
$$
      \frac7{60}C(w)\le \liminf_s\frac{\mu_s(w)}s
                \le \limsup_s\frac{\mu_s(w)}s \le C(w).
$$
Indeed in (2) each factor costs $7s k_v-60\ge(7s-1)k_v$.
For the upper bound lift one fixed least-cost proof from $Q$.
The decagons already vanish. The lifts of the defining $U^5$
relations cost a fixed number of factors independent of $s$.
Each red relation gives the corresponding $v^5$ at cost at most
$s k_v$ by (3). If $w\ne1$ in $B$, all the counts are infinite.

This specialization controls a weighted proof cost relative
to the indicated short relations. An estimate for one fixed
truncation of the allowed roots cannot establish infinitude.

## Replay and scope

Run with Python 3.10 or later and assertions enabled.

~~~sh
python3 -B research/burnside-5/code/shear/padded-length.py
~~~

This replays S128, checks the modified endpoint bounds and checks
the spelling arithmetic. The infinite presentations, diagram
reductions and normal length comparison are on paper, outside
Lean. Neither the Engel nor the literal word has been decided.
