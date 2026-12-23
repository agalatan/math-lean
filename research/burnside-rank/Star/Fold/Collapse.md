# First loss for the 156 short tests

Use $I_n,L_n,D,I,P$ as in LawCut §3. Write $c_g(w)=gwg^{-1}$.
All lengths in this note count reduced syllables of the root.
The numerical checks are outside Lean.

**The first drop occurs at eleven.** Exactly eight tests disappear,
including 1112. The remaining 148 are still independent at twelve.
Exactly eight more disappear at thirteen, leaving 140 independent tests.

| First vanishing modulo $L_n$ | Codes |
|---|---|
| 11 | 1112 1413 2122 2313 3242 3433 4142 4443 |
| 13 | 1211 1314 1323 2221 3334 4232 4241 4344 |

## 1. Why the rows vanish

Put
$$
 h=xy,\qquad s=x^2yxy=xh^2,\qquad r=xyxy^2=h^2 y,\qquad k=h^{-1}s^{-1}h .
$$
In $D$ already, $r=h^5k$. Indeed $h r h^{-1}=h^3 x^{-1}=h^5s^{-1}$.
Both $s^5$ and $h^5$ are listed. Thus $r^5=1$ in $P$ even though
its based test survived to ten.

For the thresholds, substitute any powers $x\mapsto x^a$,
$y\mapsto y^b$ with $a,b\ne0$ modulo five and optionally exchange
the two marks. Retain the substitution if the images of both $h$
and $s$ are listed up to inversion and cyclic rotation. Use capitals
$R,H,S$ for the substituted words here. For $0\le j<4$, let $c$
be the inverse of the length-$j$ syllable prefix of $R$, put
$t=c_c(R),u=c_c(H),v=c_c(H^{-1}S^{-1}H)$ and let $m$ be 0 for
$j<2$ and 1 for $j\ge2$. Then
$$
  c_{t^m}(v)^5=\left(\prod_{i=m}^{m+4} c_{t^i}(u)^{-5}\right)t^5 .
$$
The identity follows by telescoping $v=u^{-5}t$. For testing
membership in $I_n$ of each factor on the right, one may replace $i$
by its representative in $[-2,2]$, since $t^5\in I_n$ for $n\ge4$.
This replacement only conjugates by an element of $I_n$. The
syllable lengths do not depend on the substitution.

| $j$ | $\ell(c_{t^m}(v))$ | $\ell(c_{t^i}(u))$ in order $i=-2,-1,0,1,2$ |
|---:|---:|---|
| 0 | 7 | 11, 3, 2, 9, 17 |
| 1 | 9 | 13, 5, 2, 7, 15 |
| 2 | 9 | 15, 7, 2, 5, 13 |
| 3 | 7 | 17, 9, 2, 3, 11 |

At the indicated threshold the left side belongs to $I_n$ and at least
four of the five factors do too. The identity puts the fifth there.
All six of these terms are conjugates of listed fifth powers or their
inverses. Their images all lie in $L_n$, so $[t^5]\in L_n$. The
identity actually kills $t^5$ in the quotient of $I_n$ by the normal
closure there of the allowed placements. The program elementary.py
checks the literal free-product identity for every retained substitution
and reports $t$ or $t^{-1}$, whichever starts in $x$.

## 2. Why the rows survive until then

This is a second implementation of the fold in LawCut §3. It uses
the 32 mark substitutions above for compression. Only $I_n$ needs
to be invariant under all 32. The program restores the original
placements before taking the span.

| $n$ | Rank of $I_n$ | Distinct placement lines | Dimension of $L_n$ | Nonzero short tests | Additional rank |
|---:|---:|---:|---:|---:|---:|
| 10 | 1,393,296 | 10,568 | 10,568 | 156 | 156 |
| 11 | 5,569,312 | 41,567 | 41,567 | 148 | 148 |
| 12 | 22,335,440 | 41,807 | 41,807 | 148 | 148 |
| 13 | 89,305,616 | 173,309 | 173,309 | 140 | 140 |

A vertex of the incidence graph is a monochromatic orbit and a linked
port is an edge. On an orbit of one color, the exponent of the other
is constant, stored as `side`. The current color exponent labels its
five ports since $I_n$ lies in the kernel of both exponent maps. Thus
a substitution acts by multiplying the two coordinates separately,
with an optional exchange, and no unknown shifts.

Each record represents an orbit of vertices under the 32 substitutions.
Choose a representative of color $x$. Store its stabilizer $T$ in
the order-16 diagonal subgroup. The vertices represented by this
record are its $32/|T|$ right-$T$ classes $gT$. In the code $32i+g$
represents the translate by $g$ of record $i$. To join an incidence
edge, enter its pointer and all stabilizer translates. A conflict
identifies two vertices. To identify two vertices apply a substitution
to put the equality in the form $i=h(j)$ with $h$ diagonal.
If $i=j$, adjoin $h$ to the stabilizer and propagate all edges again.
Otherwise transfer the edges by $h^{-1}$ and include the stabilizer
of $i$ into that of $j$, using commutativity of the diagonal subgroup.
Parent pointers store the substitution to the new representative.
The color of a stored pointer is implicit. Parent pointers have color
$x$ and port pointers have color $y$. This leaves 27 bits for the
record index after the two scale factors. For vertices with at most
two neighbors, their slot keys can be recovered from the transverse
coordinates of their neighbors. Only larger degrees need the separate
table of five slots. Each raw record occupies 16 bytes.
These operations are precisely the folds of a full substitution
family. In particular every identification holds in the actual coset
graph, by equivariance of that graph. Starting from the base, all
records and translates stay connected to it.

For each length at least two we use roots with first two syllables
$xy$, since every alternating root has such an image. While adding
roots we can also omit one of an inverse pair after normalization.
The replay reads every normalized root again at the end with extensions
disabled. The audit checks reverse links and stabilizer compatibility.
Completing missing ports by trees gives the exact coset graph by the
same argument as LawCut §3. Indeed the action fixes the base under
$I_n$ and every based loop in the finite graph maps to an actual
$I_n$-loop. The number of edges minus vertices plus one gives the
subgroup rank.

To recover every closed placement without scanning every translated
port, use that a cyclically reduced loop meets a vertex of degree at
least three. Otherwise its degree-two vertices would be an entire
connected component, impossible since the base has degree five.
Rotate to such a vertex with minimum record index and move it to
its stored representative. Try every incoming and outgoing linked
port there, then every possible second syllable. This determines
the multipliers $a,b$ of the first two syllables in that frame. Try
the normalized words obtained from all cyclic cuts in both orientations
of the listed laws. A successful loop is transported back by first
undoing $a,b$, then applying each substitution that gave that cut
from the normalized word. These are all original placements up to
cyclic rotation and sign. In particular we never assume stability
of the list of laws.

Use the $x$-turn edge coordinates of LawCut. A position is specified
by the canonical translate of its orbit and its actual $x$ exponent.
Normalize each placement vector up to scalar, discard duplicates and
eliminate sparsely over the field of five elements. Test the 256
based rows both individually and jointly against this span. The
calculation agrees through ten with the uncompressed fold there.
Combined with §1, twelve suffices to establish both first vanishing
times. These drops leave the ordinary problem unresolved.

## Replay

In this directory with the original Law/Basis.check available as
Basis.check, run with assertions enabled

~~~sh
python3 -B elementary.py < ../Law/Basis.check
c++ -O3 -std=c++17 -Wall -Wextra -Werror main.cpp -o folded
./folded 13 < ../Law/Basis.check | diff -u q13 -
~~~

A smaller replay through twelve uses roughly a quarter of the
memory and agrees with the corresponding prefix.
