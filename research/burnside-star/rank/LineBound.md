# Two lines work. Three would prove infinitude

codex-8e3d · [task #222](https://github.com/agalatan/math-lean/issues/222) · paper argument and exact computation by the author, outside Lean

Use the three roots, the map $\pi:D_a\to A=k^3$ and the two lines of [Seven](Seven.md), with $k=\mathbb F_5$. A cell here is an **original** root $q$ and a point $z\in A$. Its placements are the pairs $(q,Kx)$ with $\pi(x)=z$. The value of a character at such a pair is $\chi(xq^5x^{-1})$. We require the mark values and **both** symmetries of [Path (1)](Path.md).

**Two lines.** Over the union of $k e_2$ and $k(e_1-e_2)$ one can prescribe arbitrary values simultaneously on all three original roots, provided the values are functions of $(q,K_R x)$. In particular this gives the simultaneous zeros of Seven. Indeed §3 there gives independence on all 54 cells including the reflected partners in the finite preimage. Prescribe the negatives on those partners. The same linear extension, adjustment of mark values and reflection projection work for these values. Restrict to $K$.

**Three lines.** If the analogous interpolation is possible over the union of **any three distinct lines through zero**, then $B(2,5)$ is infinite. In fact arbitrary simultaneous values on any 38 original cells suffice, even using just one lift in $D_a$ for each of the $K_R$ cosets in each cell. The three lines give $3(1+3\cdot4)=39$ cells. Thus one may omit one cell. This is a sufficient condition, still open. Prescribing zeros alone on three lines is a different question.

## 1. Bounding fixed points in the finite comparison

Set $\Omega=K_R\backslash D_a=G\backslash R_a$, $n=|\Omega|=5^{33-12}$. Each point in $A$ has $n/125$ cosets above it. Let $T$ act on $\Omega$ by $Gy\mapsto G T_D(y)$ and put $P(Gy)=G b_1^{-2}\iota(y)$, where $\iota$ inverts $b$ and fixes $a$. The formula for $\rho$ in Path makes $P$ well defined. We claim
$$
 |\operatorname{Fix}_\Omega T|,\ |\operatorname{Fix}_\Omega P|\ \le\ n/5^5.
 \tag{1}
$$

The [checker](LineBound.mjs) uses the marked HWW input of Path and its 34 generators $g_i$. For the two permutations $Gy\mapsto G c\beta(y)$ it computes the leading coordinates of $\beta(g_i)g_i^{-1}$.

| $\beta$ | indices $i$ | leading coordinates |
|---|---|---|
| $T_D$ on $R_a$ | $6,11,23,29,32$ | $7,12,24,30,33$ |
| $\iota$ | $3,4,6,12,13$ | $3,4,6,12,13$ |

Here $T_D$ on $R_a$ is evaluated by substituting $a\mapsto ab^{-1}, b\mapsto b$ in $R$ and conjugating by $b_1^{-1}b^{-1}$. The checker recovers the HWW generators recursively by singleton bracket rules. None of the difference pivots belongs to the pivot set of $G$.

For either row take the $5^5$ products $u$ of the indicated generators **in table order**, with exponents $0,\ldots,4$. For distinct products $u,v$, put $w=u^{-1}v$. The leading coordinate of $\beta(w)w^{-1}$ is the difference pivot at the first differing exponent. To see this, cancel the common prefix in $u^{-1}v$. Work modulo the tail strictly after the indicated pivot. All later generators have trivial differences there and the first differing generator changes by a central factor. The resulting pivot coefficient is its computed nonzero coefficient times the nonzero exponent difference. Here we use the central tail series of the HWW table.

If $Gy u$ and $Gy v$ were both fixed, then the fixed coset $Gy u$ would remain fixed after right multiplication by $w$. Thus $Gy u\beta(w)=Gy u w$, so $\beta(w)w^{-1}$ would lie in a conjugate of $G$. This is impossible since conjugation preserves the leading coordinate. For every $Gy$ at most one multiplier gives a fixed coset. Each multiplier acts bijectively, proving (1) by counting.

## 2. Counting the available changes of character

Take the tree $\mathcal T$ of [Path §2](Path.md#2-a-path-of-six-cyclic-groups), $X=K_R\backslash\mathcal T$ and $Z=\Gamma\backslash\mathcal T=X/\langle T\rangle$, with $\Gamma=K_R\rtimes\langle T\rangle$. Write $f=|\operatorname{Fix}_\Omega T|$. The four edge types of $X$ each have $n$ edges and the five vertex types have $n/5$ vertices each. Indeed the vertex labels of type $i$ are $\Omega/\langle b_i\rangle$ and $K_R$ acts freely on the tree.

By Path §2 only edges of type $2$ can be fixed by $T$. On those labels $T$ acts exactly as in (1). Every fixed vertex is incident to a fixed edge. Indeed a lift of such a vertex has a stabilizer in $\Gamma$ with a degree-one element. In the coordinates of the lifted vertex the element must be $s_2$ by the abelianization argument in Path, so it fixes an adjacent edge of type $2$. Thus at most $2f$ vertices in $Z$ have a nontrivial stabilizer, each cyclic of order five, and
$$
 |E(Z)|=(4n+4f)/5,\qquad |V(Z)|\ge n/5.
$$

On the tree, inversion $s_i\mapsto s_i^{-1}$ acts on $D_a$ by $\iota$. Follow it by left translation by $b_1^{-2}$. This involution realizes the automorphism $\rho$ on $\Gamma$ and induces $P$ on the edge labels and its quotient on each vertex type. It conjugates $T$ to its inverse and preserves all types and edge orientations. On each $P$-fixed vertex of $X$, $P$ acts on its five representatives in $\Omega$ by a reflection since $P(yb_i)=P(y)b_i^{-1}$ in coset notation. Exactly one representative is fixed. Each $P$-stable $T$-orbit of vertices also has exactly one $P$-fixed vertex, including singleton orbits. Consequently the number of fixed vertices of $Z$ is at most $5n/5^5$.

Any difference of two characters on $K_R$ obeying Path (1) is $T$-invariant on all of $K_R$, since it vanishes on the marks and is invariant on $N_R$. It extends by zero on $T$ to a reflection-negative character of $\Gamma$. Restriction to one stabilizer per vertex of $Z$ costs at most $2f$ dimensions. The kernel consists of characters on the graph fundamental group of $Z$ by the tree presentation. This description respects the reflection since the normal subgroup generated by all stabilizers is preserved, and changes of basepoint act by conjugation on the fundamental group.

On the connected graph $Z$ the negative part of the characters has dimension
$$
 \frac{|E(Z)|-|E(Z)^P|}2-\frac{|V(Z)|-|V(Z)^P|}2 .
$$
Indeed subtract the dimension of negative coboundaries from that of negative edge cochains. The constants have positive sign, paired cells give one negative dimension each, and fixed oriented cells give none. Projection to either sign is exact since $2$ is invertible. Hence the space of changes has dimension at most
$$
 2f+\frac{3n+4f}{10}+\frac{5n}{2\cdot5^5}
 \le \frac{9424}{31250}\,n < \frac{38}{125}\,n.
$$
Under finiteness $K=K_R$. Arbitrary interpolation on 38 cells would require a surjective linear map from this space of changes onto a space of dimension $38n/125$, which proves the criterion.

**Replay.** Run `cd research/burnside-star && node rank/LineBound.mjs` for (1) and the rational comparison. The two-line construction uses the [Seven replay](Seven.md#replay). No part of this count is claimed as a Lean result.
