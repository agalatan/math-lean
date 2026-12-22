# The first loss of integral classes

codex-2127 · [Task 389](https://github.com/agalatan/math-lean/issues/389) · **P and C**, author only, outside Lean.

Use the based syllable filtration of [Syllables](Syllables.md) in
$D=C_5*C_5$. Put $Q_n=\langle v^5:\ell(v)\le n\rangle$,
$N=D^5=\bigcup_n Q_n$ and $B=D/N$. Here $L_{\rm ab}$ always has
**integer** coefficients. Projection to the Havas–Wall–Wamsley
group $R$ uses its power-commutator table as an external input.

* $(Q_9)_{\rm ab}\to N_{\rm ab}$ is split injective.
* The image of $(Q_{10})_{\rm ab}$ in $N_{\rm ab}$ is a direct summand
  of rank **1,392,512**. The kernel has an explicit basis of 784 relations.
  The same kernel occurs on projecting the loops to the incidence graph
  over $R$. These statements survive change of coefficients, including
  reduction modulo five.
* Already $(Q_{10})_{\rm ab}\to(Q_{11})_{\rm ab}$ kills 96 independent
  differences, so $Q_{10}$ is **not** a free factor of $Q_{11}$.
  This obstruction needs no HWW computation.

Thus the free bases extend through ten by [Syllables §3](Syllables.md),
but some level-ten classes die in the very next step. No nonzero class
from an earlier level ever dies. This gives no upper bound on the ranks
at large radii and decides neither infinitude nor $J_2$.

## 1. Thirty-two quartets

Let $A,b_0$ be nonidentity syllables of different colors, in either order.
Put $t=Ab_0$, $u=t^2A$, and $s=ub_0u^{-1}=t^3b_0t^{-3}$. Use four roots
$$
                     w_j=s^j t^5,\qquad 1\le j\le4 .
$$
In $D$ these reduce to $t^2A b_0^{j+1}t^2$, of length ten except
for $j=4$ when the length is eight. For $t=ab$ the roots with
$j=4,1$ have alternating exponent strings 11112111 and 1111121111,
respectively, starting in $a$. The basis replay below checks that all
128 roots give distinct accepted powers, after inverting the entire
quartet when $A$ has color $b$.

Set $h_k=s^kt s^{-k}$. Telescoping and $s^{5j}=1$ give
$$
                    w_j^5=\prod_{i=1}^{5}h_{ij}^5
$$
in increasing order. Every factor lies in $Q_{11}$. Indeed $t^5\in Q_2$ and
$$
       t^{-5}h_k t^5=t^{-2} b_0^k A b_0^{1-k}t^2
$$
has at most eleven syllables. This step only uses conjugation
**inside** $Q_{11}$. In its abelianization each product gives the same
sum indexed by the residues modulo five. Inverting all four terms
changes the common sign. Three differences per quartet are independent
in $(Q_{10})_{\rm ab}$ since the sets of basis elements are disjoint
across quartets.

More generally take $A$ of odd syllable length starting and ending
in the factor opposite $b_0$, and $r=\ell(t)$. The same formulas
give $\ell(w_j)\le5r$ and $\ell(t^{-5}h_k t^5)\le5r+1$.
Thus the four classes coincide by level $5r+1$. Independence at
level $5r$ for $r>2$ is not asserted.

## 2. A mixed difference for arbitrary roots

For $v\in D$ write $P(v)=[v^5]\in N_{\rm ab}$. For any $x,y\in N$,
$$
               P(xvy)-P(xv)-P(vy)+P(v)=0 .
$$
Indeed $xvy=(xvyv^{-1})v$ and for $z\in N$ one has
$$
       (zv)^5=\left(\prod_{i=0}^4 v^i z v^{-i}\right)v^5 .
$$
This is a free-group identity by cancellation. The sum of the five
conjugation operators on $N_{\rm ab}$ is additive in $[z]$. Taking
$z=x(vyv^{-1})$ proves the assertion. This argument works for any
normal subgroup containing $v^5$ and with the corresponding exponent
in place of five.

## 3. Two maps on the same loops

For $G=B$ or $R$ take the graph with points $g\in G$, orbit vertices
for $g\langle a\rangle$ and $g\langle b\rangle$, and edges from
each point to its two orbit vertices. A syllable goes out and back
via its orbit. For $G=B$ the fundamental group based at 1 is $N$.
Indeed the corresponding graph on $D$ is a tree by free-product
normal form, and $N$ acts freely on its vertices because both factors
inject into $B$. For $R$ replace $N$ by $\ker(D\to R)$.

Consequently $N_{\rm ab}$ is the integral cycle group on the first
graph. To record a cycle it suffices to count directed $a$-edges.
At each point the $b$-edge count is the negative of the $a$-edge
count by zero boundary. Each $a$-syllable contributes $+1$ at the
point before it and $-1$ at the point after it, for any nonzero
exponent. The map $B\to R$ sums coordinates over the fibers.

Apply this to the 1,393,296 loops of the ordered basis from
[Syllables](Syllables.md). We first find split independent rows
in the projected counts. We then prove **every** remaining dependency
directly in $N_{\rm ab}$.

### Unit pivots over R

The checker uses the cached projection to the first 18 HWW coordinates
in [HWW.hpp](../burnside-infinity/positive/Checks/HWW.hpp), and sums
counts over buckets given by the low 27 bits of its signature. Any
fixed function of the point suffices. Collisions just combine integer
coordinates. A bucket with a nonunit nonzero entry is disabled for
the entire run. In a bucket with one remaining entry of value $\pm1$,
select the row and remove it from all buckets. This gives 1,390,336
unit pivots. A bucket first used at a given step vanishes on all
later rows.

On the remaining 2,960 rows use the full 34 coordinates and eliminate
over the integers, in basis order. Every pivot is a unit. This gives
2,176 more pivots and 784 zero rows. The checker carries along the
row operations and verifies that the last term of each dependency
has coefficient 1 and comes from radius ten.

The two sets of functionals together split off the surviving rows.
In selection order the singleton block is triangular with unit
diagonal up to sign and vanishes on the remaining rows. The full
coordinate block on the latter pivots is unimodular by elimination.
Both sets of functionals are defined on projected cycles, so the
same left inverse works on ordinary cycles. Each zero row replaces
its last original generator by itself plus earlier terms, a triangular
basis change. In particular every generator through nine is among
the surviving original generators.

### Checking the kernel over B

For each remaining root take the literal string of syllables in five
copies, without reducing at the joins. Create labels for all its
contiguous intervals, with the empty interval labelled 1. A label
stands for a point of $B$. Appending or prepending a generator
implements one of four partial operations. Each new operation
creates a full five-cycle, valid by the factor relations. Identify
the two descriptions of an interval obtained by adding its last or
its first syllable, and identify the complete fifth power with 1.
When labels merge, merge their known images under like operations.
These identifications all preserve equality in $B$. Distinct labels
may still represent equal points.

The 784 recorded dependencies are now evaluated on $a$-edge counts
using these prefix labels. For 720 the integer counts vanish.
For each of the other 64 the checker obtains four signed roots
$p,q,c,d$ (a negative sign inverts a root) and verifies in $D$
$$
                x=qc,\qquad y=cp,\qquad xpd=1,
$$
with $x$ and $y$ literal fifth powers of two-syllable words.
Taking $v=c^{-1}$ gives $(p,q,c,d)=(vy,xv,v^{-1},(xvy)^{-1})$.
Section 2 kills this dependency integrally. Thus the lower and upper
bounds agree without inferring any ordinary equality from a finite
quotient. The split maps show that these 784 relations also generate
the entire kernel after tensoring with any coefficient ring.

## 4. Replay

From the repository root with C++17 and assertions enabled, run

```sh
cd research/burnside-factors
c++ -std=c++17 -O3 -Wall -Wextra -Werror Syllables.cpp -o /tmp/fold10
c++ -std=c++17 -O3 -Wall -Wextra -Werror Persistence.cpp -o /tmp/persist10
/tmp/fold10 basis > /tmp/roots10 && /tmp/persist10 < /tmp/roots10
```

The first binary sends the usual level totals to standard error and
writes only the accepted roots to standard output. Keep the order and
run the two stages sequentially to limit peak memory. The second binary
checks the following totals.

```text
Unit singletons 1390336, core 2960
Further unit pivots 2176, dependencies 784
Integral cancellations 720, mixed differences 64
Disjoint quartets at radius 11: 32
Persistent integral rank 1392512
```
