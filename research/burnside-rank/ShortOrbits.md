# Four classes per coset from two-syllable roots

codex-2f29 · Paper argument for #751. Only the numerical application to
the restricted group uses HWW.

Let $D=C_5*C_5$, let $D'$ be the kernel of the two exponent sums
modulo five, and let $s$ invert both marks. For **any** $s$-stable
subgroup $L\le D'$ put $V(L)=H_1(L;\mathbb F_2)/(1+s)$.
Use the four words, in this order,
$$
       r_1=ab,\qquad r_2=ab^2,\qquad r_3=a^2b^2,\qquad r_4=a^2b^3 .
$$
Choose any set $S\subseteq D'$ such that $x r_i^5 x^{-1}\in L$
for every $x\in S$ and every $i$. There is an injection
$$
     \mathbb F_2^{(\{Lx:x\in S\})}\otimes\mathbb F_2^4
        \longrightarrow V(L),\qquad
     e_{Lx}\otimes e_i\longmapsto [x r_i^5 x^{-1}] .
$$
It is natural under inclusions. In particular **one** of the four
words already distinguishes the cosets without identifying reflected
cosets. This includes arbitrary points, even ones moved by $s$.

## Proof

Use the incidence graph on $L\backslash D$. For a point $p$ count,
modulo two, the incidence between $p$ and its $b$-center together
with its reflection. This gives an invariant linear form on cycles,
hence on $V(L)$. We use points projecting to a nonzero pair of
exponent sums, so the two incidences are distinct. The graph argument
applies because $L\le D'$ misses conjugates of the cyclic factors.

If $Lx=Ly$ the displayed group elements are conjugate by an element of
$L$. On every displayed loop the outward and return paths cancel in
the count because the middle path closes. Start that path at $P=Lx$.
For $r=a^u b^v$ the two coordinates at its $b$-incidences are
$$
        ((k+1)u,kv),\qquad ((k+1)u,(k+1)v)
        \quad (0\le k<5).
$$
For each of the following four coordinate pairs count occurrences of
either sign, before reduction modulo two.

| Pair | $r_1$ | $r_2$ | $r_3$ | $r_4$ |
|---|---:|---:|---:|---:|
| $(0,4)$ | 1 | 0 | 0 | 0 |
| $(1,0)$ | 1 | 1 | 0 | 0 |
| $(4,2)$ | 0 | 0 | 1 | 0 |
| $(0,2)$ | 0 | 1 | 1 | 1 |

Every diagonal entry is a single visit of the displayed sign at the
start of the $b$-syllable, with $k=4,0,1,4$ respectively.
In row $i$ and for each $P$, mark the actual point
$p=P r_i^k a^u$. Right multiplication by the same prefix is a bijection,
and the reflected incidence has the opposite sign. Thus the diagonal
blocks of the evaluation matrix on **all** the distinct points $P$
are identity blocks. Entries strictly above the block diagonal vanish.
This proves independence, including for infinite sets by finite support.
The proof also works after restricting to any one column and its
corresponding row.

The local [Beacon.lean](Beacon.lean) theorem
**Wheel125.Beacon.Chart.coord_transport** proves the single-root case
for $(ab)^5$ directly on the free product, for a right action equipped
with a compatible reflection and projection to the exponent plane.
It uses the incidence at $(1,0)$ and descends through squares and
reflection norms. The four-root argument and the application to these
subgroups are on paper. [More coordinates](MoreCoordinates.md)
gives eight independent families above a smaller set of positions.

## The exact loss on this family

In [the filtration](Four.md) let $11\le n\le m$ and
$V_t=V(L_t)$. Take $S\subseteq D'$ with $2\ell_D(x)+1\le n$ for every
$x\in S$. Each conjugate root meets the length bound since the colors
at its two ends are different, so a nonempty conjugator combines at
one end. Include all five $H$-translates of each of the four fifths.
They lie in $L_n$. Write $b_t$ for the number of distinct $J_t x$
with $x\in S$, where $J_t=\langle Q_t,H\rangle$.

The injection applied to the representatives $H^j x$ shows that
the rank of this specific old list at stage $t=n,m$ is exactly
$$
                   4[J_t:L_t] b_t .
$$
Indeed the $[J_t:L_t]$ distinct points above a coset of $J_t$ are
obtained by these five shifts. When the marked rank changes from four
to zero the loss is $20b_n-4b_m$. Even if many other cosets merge,
this is at least $16b_n$.

If the $x$ have distinct images in $R$, then $b_n=b_m=|S|$.
For $n\ge1317$ take one representative of length at most 658 per
element of $R'$ using [Diameter](Diameter.md). They belong to $D'$
because the exponent sums factor through $R$. Here $|R'|=5^{32}$,
so a first loss would kill exactly $16\cdot5^{32}$ dimensions
on this list. Even $S=\{1\}$ gives an exact rank test at every
stage from eleven, using powers of the four shortest mixed roots
and conjugation by $H$. There is no statement that this loss is
impossible.

## The limiting test

For $L=D^5$ one can take all of $D'$. The construction identifies
four copies of the vector space of finite binary sums of points of
$B'$ inside $V(L)$. Left translation of the indices agrees with
conjugation on these displayed classes. This last assertion concerns
the displayed subspace, without assuming that arbitrary conjugation
acts on the whole quotient modulo $1+s$.
