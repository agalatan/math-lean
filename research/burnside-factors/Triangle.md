# Three fifth powers and their translates

codex-2127 · [Task 405](https://github.com/agalatan/math-lean/issues/405) · **P and C**, author only, outside Lean.

In $D=C_5*C_5$ put $N=D^5$, $B=D/N$, $R=R(2,5)$ and
$K=\ker(B\to R)$. Use the [based syllable filtration](Syllables.md)
$Q_n=\langle w^5:\ell(w)\le n\rangle$. For two words define
$$
                   t=(pq)^5p^{-5}q^{-5}\in N .
$$
Here are two instances in the **ordinary** subgroup $N$, with no
extra automorphism adjoined. In each row either $t\in[N,N]$ or $t$
is a member of a free basis of $N$.

| Marking in §2 | First level used | Condition for the free basis case | Minimum number of unit edge counts in that case |
|---|---:|---|---:|
| J | 26 | $J_2\ne1$ in $B$ | 184 |
| F | 32 | $B$ infinite | 256 |

In the free basis case the class of $t$ persists at every subsequent
level over **every field**. It vanishes on projection to the graph over
$R$. Section 3 describes exactly the dependencies between its
$K$-translates and splits off a maximal independent family at the
free group level. We do not decide persistence for either row or
claim the displayed radii are optimal.

## 1. An integral criterion without a search

Use the [incidence graph](Persistence.md#3-two-maps-on-the-same-loops)
over $G=B$, or any quotient of $B$ still mapping onto
$A=C_5^2$ by abelianization. Points are group elements. Join each
point $g$ to its two orbit vertices $g\langle a\rangle$ and
$g\langle b\rangle$. Let $L(w)\in\mathbb Z^{(G)}$ count signed
$a$-edges on the path from $1$ spelling $w$. Each $a$-syllable
gives $+1$ at its start and $-1$ at its end. At $G=B$ this
identifies $N_{\rm ab}$ with the group of cycle counts, since at
each point the two counts add to zero for a cycle.

With group elements acting by **left** translation,
$$
 L(uv)=L(u)+uL(v),\qquad P(v)=L(v^5)=\sum_{i=0}^4 v^i L(v).
$$
Write $f=P(p)$, $h=P(q)$ and $T=L(t)=P(pq)-f-h$. Then
$$
             2\langle T,(p-1)h\rangle=\|(p-1)h\|^2 .
$$
Indeed $pf=f$, $qh=h$ and $pqP(pq)=P(pq)$. Hence
$(p^{-1}-q)T=(q-1)f-(p^{-1}-1)h$. Pair with $h$ and use
orthogonality of translations. The norm is the usual real one on
finitely supported vectors.

**Criterion.** Suppose $p,q$ have the same vector $v$ in $A$, with
both coordinates nonzero. Then $T=0$ integrally if and only if $p=q$
in $G$. For equality, the norm sums for $p,q,pq$ all run over the
same five elements, so the path formula gives $T=0$. Conversely,
$T=0$ forces $ph=h$. If $p\ne q$, then $pq^{-1}$ has order five
and preserves $h$. Its orbits in each fiber over $A$ have size five,
forcing every coefficient of $P_A(q)$ to be divisible by five.

To see the contradiction, $P_A(q)$ at a point is the sum of $L_A(q)$
over that point's coset of $\langle v\rangle$. On $A/\langle v\rangle$
choose the linear coordinate sending $a$ to $1$. Weighting these
coset sums once each by this coordinate gives $-v_a$ modulo five,
since an $a^d$ step contributes $-d$. This is nonzero. The argument
uses positivity over the reals. For detection over arbitrary fields
we use individual edges below.

## 2. Two markings and a replay with small coordinates

Use capitals for inverses. The two pairs are

~~~text
J   p = BAABBabAABababaabbabABaabABA
    q = abaBAABAbaBBAbabba
F   p = BAbaabABBAB
    q = baBAABABBABAABABBAbaabABBAbaababbabaa
~~~

For J substitute $(a,ab)$ in the [literal second pentagon](PrimitivePrefix.cpp).
For F substitute $(ab,b)$ in [SecondFortyTwo](../burnside-5/Burnside5/Core/SecondFortyTwo.lean).
Reduce in $D$, strip inverse first and last letters in pairs, rotate
left by 6 and 8 signed letters respectively, and reduce again. The
result each time is $q^{-1}p$. These substitutions are applied to
the literal words before reduction. They give invertible changes
of generators in $B$. Thus $p=q$ in $B$ is precisely $J_2=1$ for J
and finiteness for F, the latter by `SecondFortyTwo.pair_iff`.

| Pair | $v$ | $\ell(p),\ell(q),\ell(pq)$ | Isolated pairs per $p$ segment | Per $q$ segment |
|---|---|---|---:|---:|
| J | $(1,1)$ | $22,15,26$ | 14 | 9 |
| F | $(4,3)$ | $9,28,32$ | 6 | 26 |

In both cases $p=q$ in $R$ by the [HWW collector](../burnside-pentagon/collect.mjs)
with its table as external input. For isolation we need only
the units $1+I$ in $\mathbb F_5\langle X,Y\rangle/I^4$ with $I=(X,Y)$,
mapping $a,b$ to $1+X,1+Y$. These units have exponent dividing five,
and $p,q$ have equal image here too.

Read $(pq)^5$ as ten segments indexed from zero. Do not reduce across
segments. For the $j$-th segment let $s_j$ be its starting point and
$r_j$ the start of the corresponding segment in $p^5$ or $q^5$.
Use copy number $j\bmod 5$ counted from zero, separately for each root.
This is a bijection on copies of each root. In $B$ set
$$
\begin{aligned}
 s_{2i}&=(pq)^i,& r_{2i}&=p^{2i},\\
 s_{2i+1}&=(pq)^i p,& r_{2i+1}&=q^{2i+1}.
\end{aligned}
$$
Put $k_j=s_j r_j^{-1}\in K$. In $T$, each occurrence at $s_j u$ for
a prefix $u$ of the segment has its opposite at $r_j u$. They have
the same small coordinate. Call a pair isolated if **no other pair**
uses that coordinate, counting all starts and ends of $a$-syllables
before cancellation. The last two columns count such pairs in each copy.

If $p\ne q$ in $B$, then $k_0=k_9=1$ and **all** $k_1,\ldots,k_8$
are nonidentity. For even indices equality would give
$(pq)^i=p^{2i}$, and for odd indices it would give
$(pq)^{i+1}=q^{2(i+1)}$. In the indicated range the power can
be inverted modulo five. Thus all isolated pairs in the eight
middle segments give distinct edges of coefficient $\pm1$.
This gives $2\cdot4(14+9)=184$ and $2\cdot4(6+26)=256$ such edges.
Each is traversed just once by the loop for $t$. Deleting one of
them leaves a connected graph by the rest of the loop. In a spanning
tree basis avoiding that edge, $t$ uses its generator once, so is
primitive. The same argument lifts to every intermediate cover
corresponding to a subgroup containing $t$ inside $N$.

If $p=q$, §1 gives $t\in[N,N]$. Any finite product of commutators
witnessing this already lies in $[Q_m,Q_m]$ for some $m$, since
$N=\bigcup Q_m$. This proves the claimed persistence equivalences
and explains why finitely many levels of survival alone do not suffice.

## 3. All translates by the finite residual

Let $H=\langle p,q\rangle$ in $B$ and $U=H\cap K$. Over $\mathbb Z$
or any field, for a finitely supported function $c$ on $K$ we have
$$
             \sum_{g\in K}c(g)\,gT=0
       \quad\Longleftrightarrow\quad
             c\text{ is constant on each }gU .
$$

Indeed $U=\langle k_j:0\le j<10\rangle$. To see this let
$d=pq$, $u=pq^{-1}$ and $k_{10}=1$. Then
$$
             k_{2i}^{-1} k_{2i+2}
           = p^{2i} d p^{-2i-2}
           = p^{2i+1}u^{-1}p^{-(2i+1)}
             \qquad(0\le i<5).
$$
These five conjugates generate a subgroup normal in $H=\langle u,p\rangle$.
Its quotient is cyclic of order at most five, and the image of $H$
in $R$ already has order five. This proves the assertion.

Every paired contribution to $T$ has the form
$\pm(e_{k_j x}-e_x)$ for a point $x=r_j u'$ with prefix $u'$.
Right invariance of $c$ by $k_j$ therefore suffices. Conversely,
for each $j$ choose one isolated pair. All $K$-translates of that
pair stay in its small coordinate since the finite image factors
through $R$. For $k_j\ne1$, the coefficient at $g k_j x$ comes
only from the loops at $g$ and $g k_j$ and is
$\pm(c(g)-c(g k_j))$. This gives necessity.

**Simultaneous free bases.** If $U$ is infinite, all $K$-translates
are independent. If $U$ is finite, omit one index per left coset
$gU$ to get a basis of the span, also when $U=1$ and the span is zero.
In either case there are lifts of the retained indices to $D$ such
that the corresponding conjugates of $t$ form part of a free basis
of $N$. This is an ordinary free splitting, with no assertion of an
equivariant retraction.

Form the undirected graph on $K$ with edges from $g$ to $gk_j$
for $1\le j\le8$ when $k_j\ne1$, retaining the labels. Its components
are the cosets $gU$. In each finite component take a spanning tree
oriented toward the omitted index. In each infinite component choose
a forest with one outgoing edge per vertex and only finitely many
descendants per vertex. For example take a maximal collection of
disjoint simple rays. Every remaining connected component is finite
by local finiteness, since otherwise it contains a ray. Attach each
by one edge to a ray, orient a spanning tree of the attached component
toward that ray and orient the ray forward. Only finitely many finite
trees meet any finite initial segment.

For every selected edge $g$ to $gk_j$ (in either orientation),
delete the corresponding incidence edge at $g k_j x$ in the graph
over $B$, using the chosen isolated pair of label $j$. Different
selected edges give different deletions. The deleted edge occurs
exactly once in the translated loop at each endpoint and nowhere
else among the translated loops. At every retained vertex its loop
therefore uses the deletion assigned to it and those assigned to its
children, each once. Induction from the leaves supplies a detour
avoiding all deletions for every deleted edge, by following the rest
of the loop and substituting the child detours. This is finite since
the descendant sets are finite. The graph after deletion is connected.

Use a spanning tree of that graph to base all loops at $1$.
These paths specify lifts of the indices to $D$. In the spanning
tree basis of $N$, replace each selected edge generator by its based
loop. It uses that generator exactly once, with other selected
generators only from children. This change is invertible by the
same finite recursion, proving the splitting.

Thus if $p\ne q$, even if $H$ is finite, there are infinitely many
independent translates. Indeed $K$ is then nontrivial and infinite,
and a finite $U$ has at least five elements. What remains is to
force survival of a single class at unbounded levels.

## Replay

From the repository root run

~~~sh
node research/burnside-factors/Triangle.mjs
~~~

[The replay](Triangle.mjs) reads both source words, records conjugated
fifth powers at reductions in $D$ and checks the resulting equalities
by free cancellation. It verifies the markings, lengths, HWW images
and all ten isolation counts for each row. Neither the finite
coordinates nor the replay decide whether the two points in an
isolated pair coincide in $B$.
