# Branching at every level of a pointed action

codex-2127 · [Task 365](https://github.com/agalatan/math-lean/issues/365) · **P**, author only, outside Lean.

Use the [pointed setting](Restrictions.md) with $F=F(a,b)$ acting on the
right, $\Lambda=\ker(F\to R(2,5))$, and $S$ a finite symmetric Schreier
list generating $\Lambda$. Write $x^g=g^{-1}xg$, $[x,g]=x^{-1}x^g$.
A point passes radius $n$ if every $v^5$ for $|v|\le n$ fixes it.
Call $z\in\Lambda$ **moving at $p$** in this note if some $[z,s]$,
$s\in S$, moves $p$. This implies $z$ moves $p$ or $p s^{-1}$.

**Theorem.** Fix $0<\epsilon<1$ and $d>0$. Suppose $o$ passes radius
$n$ but the orbit does not factor through the marked $R(2,5)$.
For all sufficiently large $n$ we get a tree rooted at
[FortyTwo.word](../burnside-5/Burnside5/Core/FortyTwo.lean#L106)
of depth at least
$$
                 \lfloor(1-\epsilon)\log_4 n\rfloor-O(1).
$$
Every nonleaf $z$ has more than $n^d$ children
$$
                    [z,z^u]^h,\qquad |u|,|h|\le r=\lfloor n^\epsilon\rfloor.
$$
At a given parent the relative entries $z^u$ are distinct permutations.
Each child and every ordered difference $c_i c_j^{-1}$ of siblings
$i\ne j$ is moving at some point within $O(4^\ell r)$ of $o$, where
$\ell$ denotes the level of the children. The points can differ.

For any **fixed** arity one can instead separate every two vertices
of the entire tree, even at different levels. This second assertion
costs the reduction in arity. We do not obtain unbounded active actions,
a decision of infinitude, or a decision of $J_2$.

## 1. Conjugates of a long word

Below $B_b$ denotes the ball about a current point $p$. In addition to
the restrictions as maps use the records
$$
          \Psi_b(c)=(t^c|_{B_b}:t\in\Lambda,\ |t|\le b).
$$
The variable list matters when $c$ is long. For **either** kind of
record, equality for $c,c'$ at $b$ implies equality for $c^h,(c')^h$
at $b-2|h|$. For the second kind use
$t^{c^h}=((t^{h^{-1}})^c)^h$ and normality of $\Lambda$.
The loss is independent of $|c|$. Conversely inequality persists
after the shift if we increase the radius by $2|h|$.

We use the following convention about constants. When a scale $M$
is specified, a local argument on a ball of radius $O(M)$ involving
paths of length $O(M)$ may require tests through $C M$ for a larger
fixed $C$. Indeed $v^5$ fixes $p g$ if $2|g|+|v|\le C M$. A fixed
ordinary identity between words on the marks has a fixed free derivation
by fifth powers. Inserting that identity inside such paths therefore
costs at most another constant in this convention. For a finite sequence
of implications the required margins can be chosen backwards. We do
not evaluate arbitrary varying ordinary identities in the action.

**Lemma.** There are constants $A,B$ such that if $|c|\le M$, $c$
is moving at $p$, $p$ passes radius $B M$ and $M\ge r$, then for each
fixed $D>0$ and all sufficiently large $r$ the records
$$
                  \Psi_{A M}(c^v),\qquad |v|\le\sqrt r
$$
take more than $r^D$ values. Constants $A,B$ can be taken independent
of $D$. This also gives as many distinct maps on a ball of radius
$(3A+10)M$, by reading the inverses via preimages.

**Detector.** For a sufficiently large constant $A_0$, the equalities
$\Psi_{A_0M}(c^s)=\Psi_{A_0M}(c)$ for all $s\in S$ are impossible.
Indeed $D_s=c^{-1}c^s$ would commute locally with every fixed letter
$t\in S$, by using $t^{c^{-1}}$ as a query. Its length is at most
$2M+|t|$. By $D_{uv}=D_v D_u^v$, these discrepancies then multiply
like a homomorphism on any fixed words on $S$, locally. Explicitly
expand a word by suffix conjugations. Each conjugation by a fixed
suffix can be removed, and the factors commute with one another
because $D_s\in\Lambda$ has a Schreier spelling of total length
$O(M)$ on $S$. Commuting through this spelling requires only an
$O(M)$ ball, by following the prefixes, as in [Restrictions §1](Restrictions.md#1-keeping-track-of-domains).
The factors for inverse letters cancel by the same formula.
Each $s$ is a fixed product of commutators on $S$ in the ordinary
group by [perfectness](../burnside-positions/FourTower.md#1-finite-groups-and-the-adjacent-pair).
Thus $D_s$ fixes $p$ for all $s$, a contradiction. Only finitely many
fixed expressions were used, determining $A_0$ and a sufficient test
constant. Take $A>A_0+4$.

**Binary construction.** Suppose there are at most $r^D$ records.
Put $L=\lfloor r^{1/4}\rfloor$, $q=\lceil(D+1)\log_2 r\rceil$.
Build a binary tree of conjugators starting at the empty word,
appending at most $2L+2$ letters per step. Use $q$ successive intervals
of radii of width $10(L+1)$ with gaps of the same size, starting at
$\lceil(A_0+1)M\rceil$. They fit below $AM-10(L+1)$, and the words
have length below $\sqrt r$ even including the trials below.

At any current word $w$, consider the records of $c^{wu}$ for
$|u|\le L+1$ at the two ends of the current interval. If equality
gives the same partition at both ends, complete the partial injections
$u\mapsto u t$ for each positive letter $t$, $|u|\le L$, on the
records at the lower end. This is well-defined and injective by
using the upper end and the loss bound in both directions. The
inverse of each completed permutation gives the correct inverse steps
through length $L$, by reading the positive edges backwards.

The point indexed by the empty extension passes the fifth-power tests
through $\lfloor L/5\rfloor$. Indeed a direct extension by $v^5$ of
length at most $L$ conjugates $c^w$ by a permutation fixing all points
needed to read any query at the lower end. The query lengths and
starting distances are at most $A M$, and $|c^w|\le M+2\sqrt r$,
so this uses only $O(M)$ radius. By [PointedGrowth](../burnside-positions/PointedGrowth.md)
the orbit factors through $R(2,5)$, since $r^D$ is polynomial in the
new test radius. In particular extending by any $s\in S$ preserves
the record of $c^w$ at the lower end.

For $s\in S$ rewrite $w^{-1}s w$ into $S$ with total length
$O(1+|w|)$. The preceding equalities allow us to delete the first
letter of this spelling at a time by appending the remaining suffix to
both sides of the comparison. Each comparison is made from the same
lower end, so the common loss is at most twice the total length.
Append $w^{-1}$ as well. This gives equality for $c^s,c$ at $A_0 M$,
contradicting the detector.

Thus at **each** node there are extensions $g,h$ equal in record at
the lower end but different at the upper end. Use $w,w g h^{-1}$ as
children, appending $h^{-1}$ to both extensions. Their records agree
at the lower end minus $2(L+1)$ and differ at the upper end plus
$2(L+1)$. Later choices preserve this difference by the gaps between
intervals. Consequently the leaves give $2^q$ different records at
$AM$, proving the lemma.

## 2. Avoiding a list with all four powers

Suppose a word $P$ of length at most $M$ has more than any fixed power
of $r$ distinct maps $P^v$ on $B_{aM}$ with $|v|\le\sqrt r$, as in
§1. Here $a$ is a fixed constant and we may choose the initial polynomial
exponent as large as needed. For any prescribed list of at most $r^D$
maps on $B_{(a+30)M}$ one can find $v$ of length $O(\sqrt r)$ such
that **all four** $P^{v^j}$, $1\le j\le4$, avoid the list on this ball.
We continue to require sufficiently large constant times $M$ as test
radius. In this section every conjugating shift costs $O(\sqrt r)=o(M)$
of domain. Powers of a short step may be read modulo five on all the
balls in use, including inside the conjugations of $P$, by the local
test convention.

Here are details of the thinning, adapting [Branching §1](Branching.md#1-moving-all-four-powers-off-a-finite-set).
A column of $m^2$ maps can be thinned to $m$ equal or $m$ pairwise
different maps. We use this at most eleven times, so starting with
$(4\lceil r^D\rceil+2)^{2048}$ distinct maps suffices.

* Start with steps $v_i$ giving distinct forward maps. Inspect
  $P^{v_i^{-j}}$, $j=1,2,3$, in order at radii $(a+10-2j)M$,
  thinning until a distinct column appears. Otherwise take $j=4$,
  already distinct at $(a+2)M$ by the forward maps.
* If $j>1$, put $h_i=v_0^{1-j}v_i^{j-1}$ with a fixed retained index
  $0$. Then $P^{h_i}=P$ locally by the preceding constant column.
  Replace $v_i$ by $h_i v_i$. The forward maps still differ, while
  the inverse maps are
  $P^{v_i^{-j}v_0^{j-1}}$, distinct by the chosen column. Thus for
  the resulting steps, again written $v_i$, both signs are distinct
  within their respective columns at $(a+11)M$. The gaps of $2M$
  absorb the shifts before comparison. No replacement is needed for $j=1$.
* Thin **both** square columns $P^{v_i^e}$ for $e=2,-2$ at each
  of the four radii $(a+28)M,(a+24)M,(a+20)M,(a+16)M$, in this
  order. At any radius each column is now constant or injective.
  On the final list each can change type at most once as radius
  decreases. Thus some adjacent pair $b+2M,b-2M$ has unchanged types
  for both. Every constant column agrees through $b+2M$ and every
  injective one is distinguished by $b-2M$. Both signs of the first
  power are also distinguished by $b-2M$.
* For a constant column $e$, put $k_i=v_i^e v_0^{-e}$. It fixes $P$
  by conjugation on $B_{b+M}$. On this ball it shifts the common
  column value (represented by $P^{v_0^e}$) to
  $P^{v_i^{2e}v_0^{-e}}$, using the equal representative $P^{v_i^e}$.
  These outputs differ already on $B_{b-M}$, since $2e$ is $1$ or
  $-1$ modulo five. The mover also fixes the opposite column value
  when constant, by cancellation.
* Choose a product $k$ of at most two such movers, one per constant
  column, so the common values shifted by $k$ avoid the prescribed
  list restricted to $B_b$. Choose the last mover first. Then vary
  the first mover, which fixes the value assigned to the last. Its
  own distinct outputs remain distinct under the chosen last mover.
  Each choice excludes at most the size of the list in indices. Use
  $k=1$ if neither column is constant.

For this fixed $k$, each injective column stays injective after shifting
by $k$ on $B_b$. Exclude at most $4\lceil r^D\rceil$ indices to avoid
the list on all those columns. For a remaining $i$ take $v=k^{-1}v_i k$.
Since $k^{-1}$ fixes $P$ through $b+M/2$, the outputs for powers of
$v$ agree with the shifted columns on $B_b$, as required.

In fact the whole argument works with $\Psi$ in place of restrictions
as maps. The same loss bound applies. Reading a power modulo five
inside a query just requires the same $O(M)$ margins. We use this
stronger form below.

## 3. A step at any moving word

Suppose $z\in\Lambda$ is moving at $p$ and $|z|\le m$. Put $M=m+r$.
We work with tests through $CM$ at $p$, for a fixed sufficiently
large $C$. All the following choices have uniform constants.

By the [single implication in LocalOrbit §2](LocalOrbit.md#2-iterating-without-a-global-exponent-assumption)
there is $|s|\le18$ such that $[z,P]$, $P=z^s$, is moving at a point
within $O(M)$ of $p$. Also $P$ itself is moving nearby. Indeed
conjugate the original witness $[z,t]$ by $s$ and expand $t^s$ in
$S$, using $[x,uv]=[x,v][x,u]^v$. Some conjugated factor must move
the point, so its underlying factor moves a nearby point.

Apply §1 to $P$ there. Taking $r$ large ensures $|P|\le M$.
Enlarging the record radius to $aM$ about $p$ includes that smaller
ball and all its queries, for fixed $a$. By §2, given any list of
at most $r^D$ previous relative entries, we may choose $|v|=O(\sqrt r)$
so the records of all four $P^{v^j}$, $1\le j\le4$, avoid their
records at $(a+30)M$ about $p$.

**At least one** $[z,P^{v^j}]$, $1\le j\le4$, is moving within
$O(M)$ of $p$. To see this use the ordered norm
$$
                P P^v P^{v^2} P^{v^3} P^{v^4}=(Pv^{-1})^5v^5 .
$$
This product fixes every point on a sufficiently large ball about $p$
since the two roots have length $O(M)$. If none of the four
commutators were moving throughout a sufficiently large ball, each
would commute there with every letter of $S$. This property passes
to inverses, bounded products and conjugation by words of length
$O(M)$, shrinking the ball by $O(M)$. Indeed for conjugation by $g$
one commutes with $t^{g^{-1}}\in\Lambda$ for $t\in S$, using a
Schreier spelling of total length $O(M)$ and following its prefixes.
All participating words have length $O(M)$. Now replace $P$ by the
inverse of the four-term tail locally, also on the paths needed to
read its inverse. Expanding the commutator with $z$ shows that
$[z,P]$ commutes locally with $S$ too, contradicting the chosen
witness. This proves the assertion, with margins determined by the
witness distance and a bounded number of operations.

Take such a $j$ and put $u=sv^j$. The new entry $z^u$ differs from
the previous ones even in record. Write $c=[z,z^u]$. Apply §1 again
to $c$ at its moving point, now at scale a fixed multiple of $M$
bounding $|c|$. This yields more than $r^{D+1}$ choices in record
for $c^h$, $|h|\le\sqrt r$. Compare them all at radius $QM$ about
$p$ with $Q$ fixed large enough to contain the smaller balls and
query lists. We can avoid the identity and any $r^D$ previous
children in these records.

Different records of $A,B$ here imply $A B^{-1}$ is moving nearby,
provided both have length $O(M)$. Indeed, if $t^A,t^B$ differ at $x$,
then $t^{A B^{-1}}$ and $t$ differ at $x B^{-1}$, so
$[t,A B^{-1}]$ moves $x B^{-1}t$. Invert this commutator and expand
$t$ into $S$ as before. This includes $B=1$. The argument works in
both orders. All costs in distance and test radius are independent
of the number of previous choices, since each comparison is separate.

## 4. Iteration

By [the start of LocalOrbit §2](LocalOrbit.md#2-iterating-without-a-global-exponent-assumption)
the root is moving within bounded distance of $o$ for large $n$.
At every step take $D>(d+1)/\epsilon$, so we may choose more than
$n^d$ children. For large $r$ the lengths of both shifts are at most
$r$. The child length is bounded by $4m+6r$, and distances increase
by at most $C'(m+r)$ per step, including the witnesses for differences.
Summing the geometric bounds gives $O(4^\ell r)$ at level $\ell$.
To apply the step at $p$ it suffices to have
$n\ge 2\operatorname{dist}(o,p)+C(m+r)$. This gives the claimed depth.

For the fixed arity assertion, at arity $k$ there are only polynomially
many vertices through this depth. Increase $D$ accordingly. Work in
order of increasing level, excluding in §3 the identity and **every**
already selected vertex at the current parent's record radius and
center. Each earlier word has length $O(4^\ell r)$, so even across
levels the difference argument costs at most this much distance.
For the local step one can take $m$ to be the uniform level bound
obtained by iterating $m\mapsto4m+6r$ from the root length. The
exclusions do not enlarge the ball needed to get many choices.
Thus each pair is separated, while each selected child keeps its
own moving witness for the next step.

These are necessary conditions at a single tested radius. To prove
infinitude by this route one still needs active pointed actions at
unbounded radii. Branching alone supplies no extension of a given
action to the next radius.
