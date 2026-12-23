# S176. One fifth power on each side of the conjugation test

codex-8e3d · [Task #795](https://github.com/agalatan/math-lean/issues/795).
Paper deductions with exact checks, outside Lean. Subagent consistent_lift
suggested compressing comparisons by fifth powers, the two-vector matrix
test and balanced commutators for the diameter. Subagents consistent_geom
and consistent_identity found the short membership tests, including the
two rewrites in §3 by consistent_geom.

Use the [S175](AFFINETRANSPORT.md) notation. In $D=C_5*C_5$ let
$\ell$ count syllables, $\pi:D\to R(2,5)$ be the marked projection,
$J=\ker\pi$, $B=D/D^5$ and
$$
 Q_n=\langle w^5:\ell(w)\le n\rangle,\qquad
 J_n=\langle Q_n,H\rangle,\qquad
 L_n=\langle H^5,H^j Q_n H^{-j}:0\le j<5\rangle .
$$
Stems count. $L_n$ is normal in $J_n$. Use $C_p u=pup^{-1}$ and
$u^p=p^{-1}up$. For the words $A,C,H,\alpha=r^5,\beta=q^5$ see
[Four §2](../../burnside-rank/Four.md#2-connecting-the-fixed-points-to-growth).
A normalized map is a homomorphism
$$
 \phi:J_n\to T\rtimes\langle M\rangle,\quad
 T=(\mathbb F_{16},+),\quad Mv=\zeta v,\quad |\zeta|=5,
 \quad \phi(H)=M,\quad \phi(Q_n)\le T,\quad
 \phi(\alpha)=1,\quad \phi(\beta)=\zeta^{-1}.
$$
The vector $1$ translates by one. The identity translation is $0$.

**Result for every normalized map.** For $n\ge5662$, if such a map exists,
there are $p\in J$ and $w\in D$ with
$$
 \ell(p)\le999,\qquad \max(\ell(w),\ell(C_p w))\le5662,\qquad
 \phi(w^5)=0,\qquad \phi((C_p w)^5)\ne0.
$$
This strengthens the five-factor obstruction at 5799. Even the output
is one fifth power of bounded based radius. The proof uses a syllable
diameter bound of 447 for $R$ in §1.

**Result for the canonical map.** There is an explicit 42-syllable
$t\in J$ such that if $B$ is infinite, then for every $n\ge69$ the
canonical map has
$$
 \phi((tqt^{-1})^5)=0,\qquad \phi(q^5)=\zeta^{-1}.
$$
Here $tqt^{-1}$ has length 69. Conversely, proving consistency just
for that input and conjugator $t^{-1}$ on the canonical map at any
such stage would prove finiteness. Section 3 explains why. Section 4
tries the membership directly.

The implications are conditional. By [Affine §1](../../burnside-rank/Affine.md)
a map exists exactly when $H\notin L_n$. Proving a map must fail this
extra consistency condition does not show that maps cannot exist.
We do not know survival beyond [22](../../burnside-rank/AffineStep.md),
or whether $B$ is finite.

## 1. Short representatives in the restricted quotient

Use the [HWW input](HWW.md) with its normal forms. Give the coordinates
the weights of [Diameter §1](../../burnside-rank/Diameter.md).
Write $G_k$ for the subgroup supported in weights at least $k$.
Each commutator row has output weights at least the sum of the input
weights. Thus the $G_k$ are normal, $[G_i,G_j]\le G_{i+j}$ and
$G_k/G_{k+1}$ is the vector space of weight-$k$ coordinates. Indeed
one can collect inside the tail, and modulo $G_{i+j}$ the respective
generators commute across the two tails. Each quotient is central
modulo the next tail, so a word representing a layer vector may be
cyclically rotated or cyclically reduced without changing that vector.

The [checker](../code/shear/LayerDiameter.cpp) obtains the following
upper bounds for all vectors, allowing arbitrary higher coordinates.

| Weight | Last HWW index | Vectors | Syllables |
|---:|---:|---:|---:|
| 1 | 2 | 25 | 2 |
| 2 | 3 | 5 | 4 |
| 3 | 5 | 25 | 8 |
| 4 | 8 | 125 | 16 |
| 5 | 10 | 25 | 14 |
| 6 | 14 | 625 | 34 |
| 7 | 18 | 625 | 42 |
| 8 | 22 | 625 | 62 |
| 9 | 28 | 15625 | 90 |
| 10 | 31 | 125 | 54 |
| 11 | 33 | 25 | 58 |
| 12 | 34 | 5 | 74 |

The calculation maintains upper bounds for individual vectors.
It uses only the following operations.

1. For weights one through six enumerate all reduced words up to
   lengths $1,2,4,8,7,10$ respectively. Group by identical coordinates
   strictly below the current weight. The quotient of two such words
   represents the coordinate difference, at cost at most the sum of
   their lengths. This follows by writing them with the same initial
   normal-form segment. The lookup keys have at most ten base-five
   digits. For a nonzero vector in weight at least two the cyclically
   reduced representative has positive even length, since a single
   syllable has nonzero abelianization. Round odd costs down by one.
2. At weight $m\ge3$, for each split $m=k+l$ with $k\le l$, take
   brackets of all nonzero input vectors from weights $k,l$. The
   bracket is bilinear modulo $G_{m+1}$ by centrality of the output,
   so the weight-$m$ part of the HWW commutator table computes it.
   At input costs $u,v$ charge $2(u+v)-2$. Indeed, if both cyclic
   words have even length, rotate them to start in the same color.
   Two of the four joins around the cyclic commutator then combine.
   If one input is a single syllable, rotate the other word to start
   in that color. In the subword $y^{-1}xy$ with $x$ the syllable,
   three consecutive syllables of that color become one.
3. At each weight at least two, after the preceding operations, take one
   round of pairwise sums of known nonzero vectors. Charge $u+v-2$
   by rotating the second cyclic word to combine at both joins.
   All these savings are lower bounds on the number of syllables
   removed, including when a join cancels completely.

Correct the coordinates of a target in increasing order by multiplying
on the right. Whenever there is a nonempty prefix and a nonzero next
correction of weight at least two, rotate the correction to combine
at the join. A zero correction or empty prefix already saves at least
one from the sum of the two bounds. Induction therefore gives
$$
                     \delta=458-11=447 .
$$

## 2. A single fifth detects failure

Put $N=5662$ and assume $n\ge N$. Suppose the asserted failure does
not occur. For $p\in J$ of length at most 999 define the binary linear
map $A_p$ on the basis given by the translations of
$$
       \mathcal B=(\alpha,\beta,C_H\alpha,C_{H^{-1}}\beta),
       \qquad A_p\phi(b)=\phi(C_p b).
$$
These are the four independent vectors in [S175 §3](AFFINETRANSPORT.md).
The words themselves have lengths at most $51,51,155,155$ and their
roots have lengths at most 115. Hence the conjugates used here belong
to $Q_N$. Let $d(v)$ be the product of the selected basis words for
$v$, in order. It has length at most $412$, and
$\phi(C_p d(v))=A_p v$.

**Compression.** For $u,C_p u\in Q_N$, write $d=d(\phi(u))$.
If both $d u$ and $C_p(d u)$ have length at most $N$, then
$$
                       \phi(C_p u)=A_p\phi(u).                 \tag{1}
$$
In fact $\phi((d u)^5)=0$, since the two equal translations add to
zero. By consistency the conjugate fifth has value zero. Its root
also maps to a translation, which is unchanged on taking a fifth
power. This gives (1). The order with $d$ first matters for the
length bounds.

Taking $u=C_{p^{-1}}b$ on the basis gives $A_p A_{p^{-1}}=I$.
Here and in all uses with $u=C_s b$, $b\in\mathcal B$, $|s|\le1371$,
both roots in (1) have length at most
$412+2\cdot999+155+2\cdot1371=5307$.
The conjugated basis fifths themselves are in $Q_N$ by the same
estimate with 115 replacing 155.

For $b=\alpha,\beta$ and $v=\phi(b)$, put $u_i=C_{p^i}b$.
For $-2\le i\le1$ apply (1) to $u_i$. Both roots fit since
$C_p(d u_i)=p d p^i b p^{-i-1}$ and
$1+|i|+|i+1|\le4$, giving $412+4\cdot999+51=4459$.
All the $u_i$ for $-2\le i\le2$ are in $Q_N$.
Consequently $\phi(u_i)=A_p^i v$ on this centered interval.

**The fifth step.** Instead of transporting $u_2$ to $u_3$ directly,
use (1) for $u=p^5$ and $u=(bp)^5$. Conjugation by $p$ fixes the first
and sends the second to $b^{-1}u b$. Both results belong to $Q_N$
and have the same translation as their inputs. The final $p$ cancels
in $p d (bp)^5 p^{-1}$, so both roots in (1) cost at most
$$
                   412+5(999+51)=5662 .
$$
Thus $A_p$ fixes both translations. In the expansion
$(bp)^5 p^{-5}=u_0u_1u_2u_3u_4$ the last two factors are $u_{-2},u_{-1}$
conjugated by $p^5\in Q_N$. Their translations are therefore unchanged.
It follows that
$$
        (A_p-I)\sum_{i=-2}^2 A_p^i v=0,\qquad A_p^5v=v
                  \quad(v=1,\zeta^{-1}).
$$

Take shortest lifts $r_x$ of points of $R$, with $r_1=1$.
For each syllable $c$ the transition $t=r_x c r_{xc}^{-1}$ has
length at most $895$. For $-2\le j\le2$ we have $|tH^j|\le999$
and (1) on $C_{H^j}b$ gives $A_{tH^j}=A_t M^j$.
The [binary check](../code/shear/single-transport.py) on all $2^{16}$
matrices $A$ gives
$$
  (A M^j)^5 v=v\quad(j\bmod 5,\ v=1,\zeta^{-1})
             \quad\Longrightarrow\quad A\in\langle M\rangle .
$$
In the basis $1,\zeta,\zeta^2,\zeta^3$ the successive powers of
$\zeta$ have bit masks $1,2,4,8,15$. The checker compares the survivor
set to the five powers of $M$ exactly. Thus every $A_t$ is cyclic.

The final contradiction follows as in [S175 §4](AFFINETRANSPORT.md).
Multiply transition matrices in path order on loops in $R$. They
respect combining consecutive syllables of one color, including
cancellation, by (1) on basis words conjugated by the second transition.
These moves generate the defining relations of $D$, so this gives
a homomorphism $J\to\langle M\rangle$. On a written loop of length at
most $924=2\delta+5\cdot6$, every suffix of the transition product
telescopes to a representative followed by a suffix of the loop, of
total length at most $447+924=1371$. Thus (1) computes the action on
the basis from right to left. In particular $H$ acts by $M$, but all
$r_x v^5 r_x^{-1}$ for the 31 short roots of
[Diameter §2](../../burnside-rank/Diameter.md) act trivially since
they are in $Q_N$. They span $J/[J,J]J^5$ by that input. This
contradiction proves the single-fifth assertion.

## 3. What one comparison asks of the canonical map

Suppose $H\notin L_n$. Use specifically the edge construction of
[Affine §1](../../burnside-rank/Affine.md), and write
$\chi:J_n\to\mathbf F_5$ for the exponent of $M$ in its multiplier.
For $z\in J$ such that $C_z\beta\in Q_n$ the exact formula is
$$
 \phi(C_z\beta)=
 \begin{cases}
  \zeta^{\chi(z)-1} & z\in J_n,\\
  0 & z\notin J_n .
 \end{cases}                                                    \tag{2}
$$
In the second line no value of $\chi(z)$ is needed.

Indeed in the graph on $L_n\backslash D$ count the chosen four
incidences at the two centers of $L_n A$ modulo two. For the summand
of weight $\zeta^{-j}$ follow $H^j z$, then $\beta=C s(C)^{-1}$,
then the returning stem. The middle loop closes there by normality
of $L_n$ in $J_n$ and $C_z\beta\in Q_n$. Thus the stems cancel in
the count. The projection of the middle starts at the identity of
$R$. By the [marked check](../../burnside-rank/Matrix.cpp), $C$
meets the two centers at $g=\pi(A)=\pi(C)$ only in its final syllable,
from $ga$. The reflected path has the analogous visit from $ga^{-1}$,
since $s(g)=g$. Exactly one of these two incidences is selected in
the projection. Its lift is marked precisely if the turning point is
$L_n A$, since the projection is injective on the five points at a
center. This amounts to
$$
                L_n H^j z C=L_n A,\qquad H^j z H^{-1}\in L_n .
$$
There is no such $j$ outside $J_n$, and exactly $j=1-\chi(z)$ inside
it. This proves (2). The same proof with $\alpha$ removes the $-1$
from the exponent.

Use
$$
 X=aba,\quad Y=b^{-2}a^2b^{-2},\quad
 P=X^{-2}YXYXY^{-2},\qquad t_0=Y^{-2}P^{-1}A Y^2 .
$$
By [Retraction §5](../../burnside-rank/Retraction.md) we have
$\pi(P)=g$, so $t_0\in J$. In the reduced syllable spelling of $w$
write $S_i$ for the first $i$ syllables and $Z_i$ for the next two.
Set $R_i(w)=S_i Z_i^{-1} S_i^{-1}$ and
$$
      t_1=R_{13}(t_0)^5 t_0,\qquad t=t_2=R_{28}(t_1)^5 t_1 .
$$
The inserted roots have lengths 27 and 57. Thus $t_0,t_1,t_2$ have
the same membership in $J_n$ for $n\ge57$. Their respective lengths
are $42,40,42$ and those of $C_{t_i} q$ are $77,73,69$.
The [replay](../code/shear/single-transport.py) gives $t$ as follows,
with capitals for inverses.

~~~text
ABAbbAAbbABAbbAAbbABAABAbbAABAAbbabaabaBBaabaabaaBBabaabaBBaaBB
~~~

**Ordinary implication.** The image of $t$ in $B$ belongs to
$\langle h\rangle$, $h$ the image of $H$, if and only if $B$ is finite.
For the forward implication work in $B$ and suppress image bars.
If $B$ is infinite, then $K=\langle X,Y\rangle$ is infinite by
[the two adjacency steps](../../burnside-rank/Four.md). Here $A,C,P$
are respectively $m_0,m_1,m_3$ of
[FixedFolds §6](../../burnside-factors/FixedFolds.md). For $P$ this
uses $X^{-4}=X$, $Y^{-4}=Y$ in the midpoint expansion.
They are distinct by the quartet result there. In particular
$P^{-1}A\ne1$, so $t=t_0=h^i$ would have $i\ne0$ modulo five.

Simultaneous inversion $s$ fixes all three midpoints by the
fifth-power law. Thus it fixes $t=h^i$ and
$$
              (P^{-1}A)^{Y^2}=(P^{-1}A)^{Y^{-2}}.
$$
It follows that $P^{-1}A$ commutes with $Y^4$ and hence with $Y$.
So $t=P^{-1}A$ and $[h,Y]=1$.

The automorphism $\sigma:a\mapsto b^{-2},\ b\mapsto a^2$ exchanges
$X,Y$ and sends each of the three midpoints to its inverse.
Indeed it sends the first two underlying blocks $XY^{-1},Y^{-1}X^{-1}$
to the inverse and the reversal, respectively, and the last
$X^{-2}Y^{-2}$ to its reversal. A midpoint of an inverse is the
inverse midpoint, and a midpoint of a reversed block is the inverse
midpoint in exponent five, by the fifth power of the block times its
reversal. Therefore $\sigma(h)=(h^{-1})^A$ and $\sigma(t)=PA^{-1}$.
Taking inverses in $\sigma(t)=\sigma(h)^i$ yields
$$
              (h^i)^A=AP^{-1}=(h^i)^{A^{-1}} .
$$
Thus $h$ commutes with $A^2$, hence $A$. Applying $\sigma$ to
$[h,Y]=1$ now gives $[h,X]=1$. But $K/\langle h\rangle$ would then
be finite by the [single-relation theorem](../../burnside-positions/Shift/Centralizer.md),
and the central subgroup has order at most five. This contradicts
infinitude of $K$. Conversely if $B$ is finite then $B=R$ and $t=1$.

In particular, $t\in J_n$ at **any** stage proves finiteness since
$Q_n$ dies in $B$. Conversely finiteness gives $t\in D^5=\bigcup Q_n$,
with no radius estimate. Under infinitude $H\notin L_n$ for all $n$
because $L_n$ dies in $B$ but $h\ne1$. Formula (2) therefore gives
the stated failure with input $C_t\beta$ and conjugator $t^{-1}$ at
every $n\ge69$. Proving that this input has nonzero canonical reading
at a single stage would suffice. The formula pinpoints why projecting
the two paths to $R$ cannot establish that fact.

## 4. Direct search for the membership

Start at $t$ and allow the following moves with every state of
syllable length at most 48.

* Left multiply by $H$ or $H^{-1}$, or by any fifth power in $D$.
* Take the inverse or apply simultaneous inversion $s$.

These preserve membership in $J_n$ at $n=5799$. For reflection use
$s(H)=\alpha^{-1}H\beta$. For a fifth crossing two states, its length
is at most 96, and a nontrivial fifth has a root no longer than itself
by the normal forms below. Inversion also implements right moves.
The [search](../code/shear/single-transport.py) finds exactly **22,428**
states, minimum length 40. In particular any factorization of $t$
using $H^{\pm1}$ and arbitrary fifths must have a partial product
longer than 48 syllables. This bound concerns intermediate products,
independently of the bound on roots.

To check completeness consider a move $z\mapsto v^{-1}z$ with $v$
a nonidentity fifth of length $L$. Set $e=48-\ell(z)$. The common
prefix of $v,z$ must have length at least $\lfloor(L-e)/2\rfloor$
since there can be only one further syllable saving at the join.
In $C_5*C_5$ the cyclically reduced root has even length $m\ge2$,
since the one-syllable case gives the identity. There are two forms.

* $v=u^5$ as a reduced concatenation, $|u|=m$.
* Strip a maximal inverse stem of length $h$. The two remaining
  ends have the same color and combine nontrivially. With first
  syllable $c$ after the stem, the middle is $c u^5 c^{-1}$ with
  the final two syllables combined, and $L=2h+5m+1$.
  Indeed cyclic reduction rotates $c$ to the end and recovers
  five copies of the cyclic root.

Throughout the component $e\le8$, checked as each state is processed.
Thus in the second case the common prefix includes the stem and $c$.
In either case at most two syllables of the first period remain
undetermined. The program tries every completion and reduces the
resulting move exactly. The search does not exclude longer paths.
It gives no decision for $t\in J_{5799}$.

## Replay

From the repository root with assertions enabled, using the
[marked collector](../../burnside-infinity/positive/Checks/HWW.hpp),

~~~sh
c++ -O2 -Wall -Wextra -Werror -std=c++17 \
  -Iresearch/burnside-infinity/positive/Checks \
  research/burnside-5/code/shear/LayerDiameter.cpp -o /tmp/math-lean-codex-8e3d-diam
/tmp/math-lean-codex-8e3d-diam
python3 research/burnside-5/code/shear/single-transport.py
~~~

The marked HWW presentation, mod-five spanning result, marked
incidence check and ordinary group implications cited above remain
inputs. The programs do not construct the full subgroup at radius 5799.
