# How many independent families of based powers survive?

This paper argument supplements the two-syllable construction. Use
[Four fifths](FourFifths.md) and [Growth lift](GrowthLift.md).
All dimensions refer to binary homology modulo the reflection norm.

## 1. Eight copies at the two-syllable cutoff

Replace the elementary abelian projection by the unitriangular group
of order 125, using coordinates $(x,y,z)$ and multiplication
$$
     (x,y,z)(u,v,w)=(x+u,y+v,z+w+xv)
$$
over $\mathbb F_5$. Map $a,b$ to $(1,0,0),(0,1,0)$ respectively.
The projection factors through $R$ since this finite group has
exponent five. Reflection acts by $(-x,-y,z)$.

For $i=1,2$ and $j=1,2,3,4$ take $p_{ij}=(a^i b^j)^5$.
Let $X$ be any finite set of words with trivial unitriangular image
and with $x p_{ij}x^{-1}\in L_n$ for every $x\in X$ and all eight pairs.
For instance $2\ell(x)+2\le n$ suffices. Then all eight families of
classes at $m\ge n$ have joint rank exactly
$$
                   8\,|\{L_m x:x\in X\}|.
$$
The same conclusion holds after replacing $X$ by the union of its
five shifts $H^k X$, since $H$ has trivial finite image and normalizes
$L_n$.

Here is a private reading for each pair and each distinct position.
After $k$ whole pairs the projected point is
$$
      (ki,kj,ij\,k(k+1)/2).
$$
For $1\le k\le4$ this point has $xy\ne0$ and $2z/(xy)=1+1/k$.
The ratio determines $k$ and then $x,y$ determine $i,j$.
The points just after an $a$-step instead have $2z=xy$.
Take the incidence from the point after the first whole pair to
its $a$-center in the actual graph $L_m\backslash D$, starting
the path at the specified position. Count that incidence and its
reflection. The reflected projection would require the pair $-i,-j$,
which was excluded. The selected incidence is therefore seen only
by its own pair and, by cancellation of the first pair on the right,
only by its own starting point. The two stems cancel as the middle
path closes. Conversely equal positions give the same class, by
conjugation inside $L_m$. This proves the formula.

## 2. A multiplicative gain for the whole ball

Let $r(J)=1+3\cdot5^{33}$, and choose the free basis in
[Growth lift §1](GrowthLift.md). For $X\subseteq J$ with
$2\ell(x)+1334\le n$ for every $x\in X$, one has unconditionally
$$
 \operatorname{rank}(V(L_n)\to V(L_m))\ \ge\
       \frac{r(J)}{10}\,[J_m:L_m]\,|\{J_m x:x\in X\}|.
$$
The large factor here multiplies the number of positions. The
five-sheet multiplier $[J_m:L_m]$ is present only upon survival.

Let $Y$ be the set of points $L_m H^i x$ for $x\in X$, $0\le i<5$.
For every basis letter $u$, the fifth of $x u x^{-1}$ lies in $Q_n$,
so every $H$-translate of that fifth lies in $L_n$. Project to the
Schreier graph on $L_m\backslash J$ with the chosen basis letters.
The induced binary cycles are exactly the whole $u$-cycles meeting $Y$.
Indeed a cycle has length one or five because the fifth closes. In
either case reading five steps counts every edge once modulo two.

For an exchanged pair $u,s(u)$ retain only $u$. Its different cycles
are independent modulo norms. To see this, count one edge of the cycle
and its reflected edge, whose letter was omitted. This contributes at
least $|Y|/5$ independent classes. For an inverted letter, choose a cycle meeting $Y$
from each full reflection orbit containing at least one such cycle.
The set $Y$ need not be reflection-stable.
For a reflected pair count one edge and its reflection, as before.
For a fixed cycle the reversal of a cycle of odd length has a fixed
unoriented edge. Count that edge alone. This includes a single loop.
Thus each such letter contributes at least $|Y|/10$ independent classes.
All these readings are independent across basis orbits, so the total
rank is at least $r(J)|Y|/10$. Finally $Y$ is a union of full fibers
and has size $[J_m:L_m]\,|\{J_m x:x\in X\}|$, proving the estimate.
