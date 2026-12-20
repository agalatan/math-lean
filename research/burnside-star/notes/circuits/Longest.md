# A five-junction bound for a shortest obstructing circuit

codex-2127 · [task #189](https://github.com/agalatan/math-lean/issues/189) · **P and C**, author only · [replay instructions](../../README.md#circuit-replay)

This is a conditional reduction in the ordinary subgroup. It does not exclude circuits with many junctions.

Use $D=C_5*C_5$, $K$ the preimage of the star subgroup $H$ in $D$, and $X=K\backslash T$ for the Bass–Serre tree $T$. The action of $K$ on $T$ is free by the elementary auxiliary quotient in [StarSupport.md](./StarSupport.md). Write $\Psi:K\to UT_3(\mathbb F_5)$ for any lift of the two characters on $H$. For each $q\in D$ put
$$
 A(q)=[q^5]\in H_1(K;\mathbb F_5),\qquad Z(q)=\Psi(q^5)_{13}.
$$
Every $\Psi(q^5)$ is central. A dependency $\sum c_q A(q)=0$ is obstructing if $\sum c_q Z(q)\ne0$.

**Theorem.** If there is an obstructing dependency, there is an obstructing circuit for which the following properties hold. Lengths count syllables in $D$, so any nonidentity power of either factor counts as one.

1. Every cyclic root is primitive as a cyclic word (no shorter period) and shortest up to conjugation and taking powers modulo the fifth powers of all strictly shorter cyclic roots.
2. In the union of the cyclic loops, every loop of largest perimeter $5m$ visits vertices of valence at least three at least **five times**. Multiplicities of visits count.
3. For each such loop the number of edges between two successive visits is at most $13m/10$. For consecutive intervals of lengths $L,L'$ one has $L+L'<5m/2$.

The proof works for a central additive obstruction on fifth powers even without the explicit weights. By the profile theorem, the selected circuit still has nonzero quadratic coefficient. The replacements need not preserve its affine part or the number of terms.

## Minimization

Minimize the finite multiset of cyclic syllable lengths in the support of an obstruction, comparing multiplicities at the largest differing length first. This order is well-founded, for example by induction on the maximum length. A dependency splits into a sum of circuits supported within it by eliminating a coefficient at a time. At least one summand is obstructing, so any minimum is a circuit. Roots conjugate into a factor have $q^5=1$ and can be discarded. All remaining lengths are positive and even.

For the cyclic length $m$ of $q$, let $N_{<m}$ be the normal closure in $D$ of the fifth powers of all strictly shorter cyclic roots. If $q=h r^j h^{-1}$ modulo $N_{<m}$ for a shorter root $r$, expand $q^5$ in $D$. It is a product of $(h r^5 h^{-1})^j$ and conjugates in $D$ of shorter fifth powers and their inverses, in some order. Every term belongs to $K$. Thus both coordinates $(A,Z)$ of this column can be replaced simultaneously by a linear combination of shorter columns. Conjugators may be arbitrary because the columns include all roots in $D$. This contradicts minimality. It proves assertion 1, including primitivity as a cyclic syllable word.

Write $u$ for the cyclically reduced spelling of the root. In $u^\infty$ no interval of at most $m$ turns may contain more than $5p/2$ consecutive turns of even period $p<m$. Indeed rotate the root to start at that interval and replace a segment longer than half of a $p$-periodic fifth power by its inverse complement. This shortens the root modulo $N_{<m}$. At *exactly* $5p/2$ turns the same argument applies when $5p/2<m$. The inverse complement starts in the factor opposite the original first turn, so it combines with the preceding turn upon cyclic reduction. The case $5p/2=m$ is left unrestricted.

## A long shared arc

In $X$ each directed turn is labelled by the unique nonidentity factor element taking the first edge to the second. Delete the conjugating stems of the loops. A root of cyclic length $m$ gives a nonbacktracking cyclic loop of perimeter $5m$. A dependency cancels as an edge chain because $X$ is a graph. Thus any interval between visits to vertices of valence at least three has a second traversal, possibly in reverse, possibly by the same loop. In fact each edge has a second occurrence and the interior valence-two vertices force continuation in both directions. The case in which an entire component is a circle cannot obstruct. On its cyclic fundamental group the two characters lift with every element in their joint kernel mapping to one, by taking a homomorphism from their at most one-dimensional joint image into $UT_3$. Transport to the basepoint does not affect central entries, and any change of lift adds a character whose sum is zero on the dependency.

Take a largest loop. Suppose an interval of $L$ edges is traversed twice, aligning orientations by inversion if needed. Let $m\ge n$ be the two cyclic root lengths. There are $L-1$ common signed turns. If $L=m+\delta$ with $\delta>0$, there are at least $m$ common turns. We can rule out $n\mid m$. For $n<m$ it contradicts primitivity. For $n=m$ those turns determine the entire oriented periodic loop from the coincident starting edge. Different columns would therefore agree up to sign both in $A$ and in $Z$, since their based representatives are conjugate in $K$ up to inversion. They can be combined. For two distinct occurrences within one loop in the same orientation, primitivity forces a shift by $jm$ turns with $0<j<5$. If $q=gug^{-1}$, the coincident edge after a whole number of periods gives $q^j\in K$ (rotate $u$ and adjust $g$ if necessary). As $q^5\in K$, this implies $q\in K$, giving $A(q)=Z(q)=0$. Opposite orientations within one loop would make $u$ conjugate to its inverse in $D$. This is impossible since a conjugator would reflect the translation axis in $T$, with square fixing an edge. Edge stabilizers are trivial and $D$ has no involution.

Put $t=m\bmod n$ and $p=\min(t,n-t)>0$. Both are even. Let $U,V$ be the two periodic turn strings, starting at index 0, of periods $m,n$ respectively. For $0\le i<\delta-1$,
$$
 V[i]=V[i+t]=V[i+n]
$$
by $U[i]=U[i+m]$ and the common interval. Hence $V$ contains an interval of period $p$ and length $p+\delta-1$, starting at 0 or $t$. As $p\le m/3$, a forbidden segment of length $5p/2<m$ would already occur inside the common interval in $U$ if $\delta-1\ge3p/2$. In particular the segment starting at $t$ when $p=n-t$ ends by $n+\delta-1$ in half-open indexing. Thus
$$
 \delta\le 3p/2.
$$
Here $p\le m/3$ follows from $p\le n/2$ for $n\le2m/3$, and from $p\le m-n$ otherwise.

One also has
$$
 U[r]=U[r-t]\qquad (0\le r<t+\delta-1)
$$
by comparing positions $r$ and $r+m-t$ of the common interval. Therefore $U$ contains $2t+\delta-1$ turns of period $t$. If $t<2m/5$, then $\delta\le t/2<m/5$. If $t\ge2m/5$ one necessarily has $m=n+t$ since $n>t$. Consequently $z=m-2t=n-t$ is positive and
$$
 \delta\le 3z/2\le3m/10.
$$
This proves the individual bound.

## Consecutive long intervals are incompatible

Suppose two consecutive intervals have offsets $\delta_1+\delta_2\ge m/2$. By the individual bound, each is at least $m/5$. The preceding alternatives give
$$
 2m/5\le t_i\le13m/30,\qquad 0<m-2t_i\le m/5,
$$
so $m\ge10$ since $m-2t_i$ is even. Number the turns of $U$ starting with the first interval's first interior turn. By periodicity the second interval starts at index $\delta_1$ modulo $m$. Thus $U[r]=U[r-t_i]$ on the respective half-open intervals
$$
 I_1=[0,t_1+\delta_1-1),\qquad I_2=[\delta_1,\delta_1+t_2+\delta_2-1).
$$
They overlap in at least $2m/5-1$ positions.

If $t_1\ne t_2$, the two equalities give $U[r-t_1]=U[r-t_2]$ throughout the overlap. This forces a segment of period $d=|t_1-t_2|\le m/30$ of length at least $d+2m/5-1\ge5d/2$, forbidden by the shortening rule. If $t_1=t_2=t$, the equality holds throughout the union of length $t+\delta_1+\delta_2-1$. Chaining two steps gives $U[r]=U[r-2t]=U[r+(m-2t)]$ on at least $m/2-1$ positions. This again forces a forbidden segment, now with period $m-2t\le m/5$.

Hence each adjacent pair has total length strictly less than $5m/2$. Four or fewer intervals cannot cover the full $5m$ edges, proving the theorem.

**Remaining gap.** This controls only the largest loops and counts junction visits, without a disk or a bound on the topology of the dependency. It neither implies a peeling order for circuits nor rules out five or more intervals on each largest loop.

## The equal-length case

For the specific solution in [StarWeights.cpp](../../code/circuits/StarWeights.cpp) one can strengthen the invariance from $K$ to **all of $D$**. In the companion [StarWeights.cpp](../../code/circuits/StarWeights.cpp), for each grid point $u$ the calculation stores $(\operatorname{Ad}a-1)z(u)$ and $(\operatorname{Ad}b-1)z(u)$ in the same coordinates as the existing equations. It checks all three solved forms on those rows without changing the linear system. There are zero failures. The same interpolation proof applies since these operators are linear. Thus $w(gug^{-1})=w(u)$, and $w(u^{-1})=-w(u)$ by the log identity. This is a finite calculation external to Lean. Consequently at every **nonzero finite** slope $s$ contributing a nonzero $M_c(s)$, there must be at least two cyclic classes up to inversion. Otherwise $w(q)/x_q$ is constant there and the scalar character $\sum_{y_q=s x_q}c_q x_q=0$ on $x_q\ne0$ kills that total.

**Corollary.** If the cyclic lengths in the minimized circuit are all equal to $m$, at least two loops have six or more junction visits.

Indeed the equal-period argument gives $L\le m$ for every interval. Call a loop regular if it has exactly five visits. Each of its five intervals has $m$ edges and the same $m-1$ interior turns $C$. Its cyclic root is $C x^i$ where $x$ is one of the factors' generators and $1\le i\le4$. Loops sharing an edge share a whole interval. Thus each component of regular loops connected by shared edges has the same $C$ up to inversion, and the same $x$. The graph of all loops under edge sharing is connected, because otherwise the dependency splits into dependencies on smaller supports.

If all loops are regular, their projective abelianization directions either are all axial, or are distinct for distinct $i$. In the second case each nonzero finite slope contains at most one class up to inversion. The preceding scalar argument and $\sum_t M_c(t)=0$ rule out an obstruction in either case.

Suppose just one loop $W$ is not regular. Every component of regular loops meets $W$ along some $k$ of its intervals of length $m$, counted by occurrences, with $1\le k\le4$ since $W$ has at least six visits. All $k$ traversals read $C$ in the same orientation. Indeed, if the cyclic word of $W$ contained $C$ and $C^{-1}$ as subwords of length $m-1$, reflection of the indices modulo $m$ would match each turn with the inverse of its reflected turn at all but one position. Such a reflection preserves parity because the two factor types alternate. It has two fixed points, at least one of which would give a self-inverse syllable.

Restrict edge cancellation to the edges of this component. Evaluate by the exponent of the other generator $y\ne x$. This is an edge cochain on the component. At each vertex of type $y$, label its five incident edges by their relative $y$-powers from a chosen edge. The difference between the outgoing and incoming labels gives the turn exponent. Hence the sum on any path with endpoints of type $x$ is a linear function of the oriented edge chain. Every full regular loop has total zero, while the $k$ intervals from $W$ give $\pm k$ times the exponent of $y$ in $C$. Since $c_W\ne0$, that exponent must vanish. This applies to every component. All regular loops then have axial directions, and so does $W$ since it shares a block $C$. This again contradicts nonzero obstruction. The argument also proves that any regular component with a nonzero finite direction must meet at least two nonregular loops.
