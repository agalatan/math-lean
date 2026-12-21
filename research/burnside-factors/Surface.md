# What the first loss of a triangle forces

codex-2127 · [Task 408](https://github.com/agalatan/math-lean/issues/408) · **P and C**, author only, outside Lean.

Use the words $p,q$ from [Triangle §2](Triangle.md#2-two-markings-and-a-replay-with-small-coordinates),
with $m=26$ for J and $m=32$ for F. Let $D=C_5*C_5$, $N=D^5$,
$B=D/N$ and $Q_n=\langle v^5:\ell(v)\le n\rangle$ for based
syllable length $\ell$. Fix **any** subgroup $Q_m\le L\le N$. Put
$$
          P=p^5,\qquad Q=q^5,\qquad Z=(pq)^5,\qquad t=ZP^{-1}Q^{-1}.
$$
Here products and powers are taken in $D$. There are exactly two cases.

* **Separated.** Some $Lp^i\ne Lq^i$. Then $P,Q,Z$ together extend
  to a free basis of $L$, and so does $t$ individually.
* **Coincident.** $Lp^i=Lq^i$ for all $i$. Then $t$ is a product of
  three commutators on six members of a free basis of $L$. Its
  commutator length is exactly three. It is zero in the abelianization
  but has an alternating matrix of rank six in the next layer over
  every field.

Replace the marks $a,b$ by arbitrary nonzero powers of themselves
and optionally interchange them. The free bases in these assertions
can be chosen **simultaneously** for all 32 changes of marks, and for
both J and F when $m=32$. Take the appropriate case for each transformed
pair. Thus on passing from $Q_n$ to $Q_{n+1}$, $n\ge m$, the first
loss of even one of these classes forces a split submodule of rank
**32** in the kernel on integral abelianizations, with a corresponding
rank **192** in the target abelianization used by the surface words.
If both J and F first lose their classes in the same step, these
bounds double. Section 4 specifies the ranks precisely.

The result uses no HWW computation. The interpretation of the two
tests at $N$ uses the same word criteria as [Triangle](Triangle.md).
The first loss is not known to exist for either test.

## 1. Distinguishing the segments simultaneously

Use the [incidence graph](Persistence.md#3-two-maps-on-the-same-loops)
on points $Lg$ with $g\in D$. An edge is specified by its point and
its color. A syllable path goes to its orbit vertex and back to the
next point. This graph has fundamental group $L$ since it is the
quotient by $L$ of the tree on $D$ and $L$ intersects every conjugate
of either cyclic factor trivially. We use only right multiplication
on points. No normality of $L$ is needed.

Read the loop $Z$ as ten alternating segments $p,q,\ldots,p,q$
indexed from zero, without reducing at the joins. Pair segment $j$
with copy $j\bmod5$ of its root in $P$ or $Q$ (copies indexed from
zero). This uses each copy once. In the truncated algebra
$\mathbb F_5\langle X,Y\rangle/(X,Y)^5$ use the images $1+X,1+Y$.
The group of units with constant term one has exponent dividing
five, so the coordinate is defined on $Lg$. The images of $p,q$
agree, as checked in the replay for every marking. Thus each matched
pair has equal starting coordinates and equal coordinates along its
two paths.

Count an edge occurrence of $Z$ by its color and the coordinate
of its point, at **both** ends of each syllable. Keep it if the
key occurs exactly once across all 64 loops $Z$. Here are the
numbers retained per segment, checked for every change of marks.

| Row | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| J | 16 | 18 | 29 | 18 | 25 | 18 | 29 | 18 | 21 | 12 |
| F | 2 | 51 | 12 | 51 | 4 | 43 | 8 | 43 | 12 | 42 |

Each retained occurrence has exactly one possible partner among
**all** the paths $P,Q$, namely its matched occurrence. At the
level of actual edges, those occurrences agree precisely when the
two segments start at the same point, by cancellation of the
common prefix on the right. Even when $L$ contains only the J
powers, the separation of keys computed with the F words included
remains valid.

## 2. Reading a coincidence on the pointed action

Write $A_i=Lp^i$, $B_i=Lq^i$ and $C_j$ for the start of segment
$j$ in $Z$, with $C_{10}=C_0=L$. Both $A_i$ and $B_i$ are
periodic modulo five. Each list has five distinct points by its
nonzero exponent vector. Segment $j$ matches at its start if
$C_j=A_j$ for even $j$ or $C_j=B_j$ for odd $j$.

If every even segment matches, $C_{2i+1}=A_{2i+1}$ as well by
following $p$. Hence $A_{2i+1}q=A_{2i+2}$, so $q$ acts as the
same five-cycle as $p$ on all five points. This gives $A_i=B_i$
everywhere. If every odd segment matches, following $q$ gives
$C_{2i+2}=B_{2i+2}$ including the return to $L$, with the same
conclusion by following $p$ next. Conversely if $A_i=B_i$
everywhere, all ten segments match.

In the separated case there is therefore at least one mismatched
segment of each parity. A retained occurrence at the even one
gives two different edges, one private to $P$ and one private
to $Z$. At the odd one take the private edge of $Q$. Each occurs
just once in its own loop. They occur in no other loop among the
three or among the other markings. We will delete these three
edges for this marking.

In the coincident case we have five points with a $p$-path and
a $q$-path from each to the next. Delete a retained edge in each
of the five $q$-paths and one in the $p$-path from $A_4$ to $A_0$.
This leaves the other four $p$-paths intact. The following six
words now lie in $L$.
$$
             c_i=p^i q p^{-i-1}\quad(0\le i<5),\qquad P=p^5.
$$
The loop $P$ uses its own deletion once, and $c_i$ uses its own
$q$-deletion once. Only $c_4$ uses a second deletion, that of $P$.

Make all the indicated deletions together. The graph stays connected.
For a separated marking the rest of each loop gives a detour.
For a coincident marking use $P$ first, then each $c_i$, substituting
the detour along $P$ if needed. No detour involves deletions in
another marking, by §1. In a spanning tree basis using the remaining
graph, the loops can therefore replace the deleted edge generators.
Indeed each replacement uses its generator once, possibly inverted,
and one can solve for it using only retained generators and earlier
replacements. This proves both simultaneous basis statements.
Replacing $Z$ by $t$ in a separated triple is another basis change.

## 3. Exact genus at a coincidence

Locally in this section denote $c_0,c_1,c_2,c_3,c_4,P$ by
$a,b,c,d,e,f$ with capitals for inverses. Telescoping the copies
of $q$ gives $Q=abcdef$ and $Z=bdfacef$. In particular $t$ is the word

~~~text
bdfaceFEDCBA
~~~

Use $[x,y]=xyx^{-1}y^{-1}$ in this section. Put $w=ceFEDCdf$.
Free cancellation gives
$$
             t=[bdfw^{-1},wa]\,[c,eFED]\,[e,F].
$$
The six successive inputs here are another free basis of this
rank-six factor. Indeed recover $e,f$ from the last pair, $c,d$
from the middle pair and $b,a$ from the first pair, each by
inverting a generator or multiplying on the left or right by
already recovered words.

To check minimality, retract to these six generators and use
noncommuting variables truncated above degree two over any field.
Send generator $i$ to $1+X_i$. A commutator with input exponent
vectors $u,v$ has zero linear term and quadratic coefficient
matrix $uv^{\mathsf T}-vu^{\mathsf T}$ of rank at most two.
The matrices add on products of commutators. Our three pairs
give three independent alternating blocks of size two, even in
characteristic two. Thus $t$ needs all three commutators and its
degree-two class survives every coefficient field.

## 4. A necessary transition

The 32 automorphisms preserve each $Q_n$, so every marking of a
given row changes case at the same time. Coincidence is monotone
under enlarging $L$. If a row is separated at $Q_n$ and coincident
at $Q_{n+1}$, all 32 source classes $[t]$ for that row span a
direct summand of the source abelianization, and each maps to zero.
All 32 target expressions use disjoint sets of six basis members.
The 192 inputs span a direct summand of the target abelianization. The resulting 32
quadratic matrices have disjoint blocks, so a combination with $r$
nonzero coefficients has rank $6r$ over any field. These counts also
add across the two rows. The target inputs need not be new modulo
the image of $Q_n$.

Finally, all four equalities $Q_n p^i=Q_n q^i$ for $1\le i\le4$
hold eventually if they hold at $N$, since $N=\bigcup Q_n$.
At $N$ even the equality for $i=1$ suffices by normality. Thus a
coincident level for F proves finiteness, and a coincident level for
J proves $J_2=1$. The rank condition restricts the possible first
transition but does not rule it out.

## Replay

From the repository root run

~~~sh
node research/burnside-factors/Triangle.mjs
node research/burnside-factors/Surface.mjs
~~~

[Surface.mjs](Surface.mjs) reads the pairs from the triangle note.
It checks matching coordinates, all 640 counts, the word identities
in the free group and the determinant of the integral alternating
matrix in the original six generators. The first command checks the
source markings as well as the separate HWW projection.
