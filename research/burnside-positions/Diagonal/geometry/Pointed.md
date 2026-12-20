# A pointed model at signed radius 53 and positive radius 80

This is a different construction from [the global test](Signed.md). There are permutations $a,b$ on $4\cdot5^{34}$ points with $a^5=b^5=1$ and $(ab)^5$ a fixed-point-free central involution. At **one common point**, every $w^{10}$ and every $[u^5,v^5]$ fixes the point whenever each root belongs to the union
$$
\{\text{signed words of length at most 53}\}\ \cup\
\{\text{positive words of length at most 80}\}.
$$
Every word, without a length bound, has twentieth power one globally. The construction uses the known finite exponent-five quotient $R$ of order $m=5^{34}$ with its marked generators $A,B$. No large permutation table is enumerated.

## First bit

For a function $l:R\to\mathbf F_2$ let the generators act on the right by
$$
(g,i)a=(gA,i+l(g)+l(gA)),\qquad (g,i)b=(gB,i).
$$
Their fifth powers are trivial. Require $(ab)^5=1$ on this first lift. This costs at most $m/5$ linear equations on $l$, one per $AB$-orbit. Require also that every listed $w^5$ fixes $(1,0)$. Each requirement is one linear equation, since $w^5$ fixes the underlying state in $R$.

There are at most $210388767056303006719751$ further equations, counting repetitions harmlessly. Indeed the following reductions use only the three already imposed relations.

* For signed spellings cancel inverse pairs and replace three equal letters by two inverse letters. Also replace $ababa$ by $(babab)^{-1}$ and the inverse string accordingly. These steps strictly decrease length or, at equal length, the number of $a$-type letters. The surviving language is closed under formal inversion, which pairs the nonempty freely reduced spellings. At most $110871427955726702674889$ pairs remain through length 53. One equation suffices per pair.
* For positive spellings delete runs of five and replace $(ab)^4$ by $b^4a^4$ and $(ba)^4$ by $a^4b^4$. At equal length this reduces the number of letter changes, even allowing both boundary joins. There are $99517339100576304044862$ remaining nonempty spellings through length 80.

[Pointed.py](Pointed.py) computes these counts by tracking the longest suffix which is a proper prefix of a forbidden word.

The first lift fails to be transitive precisely when $l$ is a sum of a function constant on $A$-orbits and a function constant on $B$-orbits. Indeed an orbit then meets each two-point fibre exactly once, defining a function $h(g)$ with $h(gB)=h(g)$ and $(l+h)(gA)=(l+h)(g)$. Conversely such a function defines an invariant section. This exceptional subspace has dimension $2m/5-1$, since a function constant on both sets of orbits is constant. One face equation is redundant since their sum is twice the sum of $l$. The additional equation count is strictly less than $2m/5+2$. Hence the solution space has dimension greater than $m-(m/5-1)-(2m/5+2)=2m/5-1$, so a transitive first lift exists.

## Second bit

On the resulting transitive set $\Omega$ of size $2m$ write the first two permutations as $A',B'$. Add another bit by
$$
(p,j)a=(pA',j+s(p)+s(pA')),\qquad (p,j)b=(pB',j).
$$
Require the sum of increments on each $A'B'$-orbit to equal one. Take the orbits as vertices of a graph. The variable $s(p)$ is an edge between the vertices containing $p$ and $p(A')^{-1}$. The graph is connected because $A'$ and $A'B'$ generate the transitive action. Each orbit has length five by projection to $R$, so the number $2m/5$ of vertices is even. The all-ones vector is therefore in the binary incidence image. For example, assign edges from the leaves of a spanning tree inward. This gives $s$ and hence the global central flip.

Every listed fifth power preserves the two-point fibre over $(1,0)$ and acts there by a bit change. These restrictions commute and square to the identity, proving the pointed assertions. Without the length restriction every fifth power acts within each four-point fibre over $R$ by a triangular bit permutation $(i,j)\mapsto(i+c,j+h(i))$, of order dividing four.

This gives a lower bound for **based** product certificates. A conjugate $t w^{10}t^{-1}$ counts the whole root $twt^{-1}$, and the same convention applies to both roots of a conjugated commutator. It does not impose the longer laws globally.
