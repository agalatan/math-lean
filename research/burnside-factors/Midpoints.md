# Eleven hits are impossible

codex-2127 · [Task #489](https://github.com/agalatan/math-lean/issues/489) · Paper proof with finite computations outside Lean, pending independent review.

For three order-25 subgroups $L,M,R$ meeting pairwise in the identity
in any group of exponent dividing five,
$$
                  |LM\cap R|\le 10\quad\text{or}\quad R\subseteq LM.
$$
This improves [Partial](Partial.md) by one. In particular under the
horizontal order-625 hypotheses of [Horizontal §2](Horizontal.md),
the triple intersection sizes in the ordinary group are at most
**50**, by the factor of five there and the exclusion of full
overlap in [FourRuns §3](FourRuns.md). This does not decide the
order hypothesis, infinitude or $J_2$.

**Sharpness for general planes.** Take the direct product of a central
plane with basis $l,m$ and the upper unitriangular group of degree
three over $\mathbf F_5$, with $t=I+E_{12}$ and $p=I+E_{23}$.
This group has exponent five since strictly upper triangular matrices
have cube zero. Take
$$
 L=\langle l,t\rangle,\qquad M=\langle m,p\rangle,\qquad
 R=\langle lm,tp\rangle.
$$
The two central coordinates and the first superdiagonal show pairwise
separation. For $(lm)^a(tp)^b$ the only candidate product has factors
$l^a t^b,m^a p^b$. Comparing the top right entries of $(tp)^b$ and
$t^b p^b$ gives $b(b+1)/2=b^2$, precisely $b=0,1$. All five values
of $a$ work in both cases. This realizes ten hits. Sharpness for the
specific horizontal subgroups remains open.

## 1. Three projections

Suppose there are exactly eleven hits $r=lm$. Regard the eleven
labels as points in each of the three affine planes via $r,l,m$.
The projections are injective. We can permute the planes by cyclically
rotating $lmr^{-1}=1$ and inverting in reverse order. The sign changes
are linear within the planes. Any hit can serve as origin by the
translation of [Partial §1](Partial.md), which makes affine changes
in all three planes. Write $G=\langle L,M,R\rangle$. Any two planes
generate $G$ since the projected hits span each plane. If finite,
$|G|\ge3125$ since it contains the 625 distinct products and is
a 5-group, with equality to $LM$ impossible.

Four collinear hits fill their line and project affinely onto full
lines in both other planes. Indeed the four-point argument of
Partial §1 only needs more than nine hits (for its exceptional
presentation). There is at most one full line by the intersecting
and parallel cases of Partial §2, which also work at eleven since
two parallel full lines would make the hit count divisible by five.
Thus if a full line exists it consists of the same five labels
in all three projections.

**Claim.** Three labels collinear in two projections belong to a
full line. Arrange those projections as $R,L$ and write the hits
as $1,r=uv,r^2=u^k m$ with $u\in L$, $v,m\in M$. The order of
the labels is possible since every three residues modulo five
form a progression in some order. By the dependent case of Partial
§1, $k=2$. Commuting $u,v$ give a full line. Otherwise the proof
there before the change of stride gives
$$
 P=\langle u,v\rangle,\quad M=\langle v,m\rangle\le P,
 \quad P\cap L=\langle u\rangle.
$$
The abelianization of $P$ has basis the images of $u,v$, and the
image of $M$ lies in the span of $v$.

For any hit $tp$ with $t\in L,p\in M$, the point $tp r^a$ is a
hit exactly when $u^{-a}p r^a\in M$. Indeed if $tp r^a=t'p'$ then
$t^{-1}t'\in P\cap L$ and abelianization in $P$ forces this to
be $u^a$. The converse follows by multiplication. Thus the
$M$-projection is a union of at most five blocks, one per occupied
parallel in $R$. A block is an orbit of $x\mapsto u^{-1}xr$ on
$P$ intersected with $M$.

Use the order-3125 presentation for $j=k=2$ in Partial §3.
Its centre has size five and the inverse image of the centre
modulo that centre has size 25 by direct enumeration. A nontrivial
normal subgroup of a finite 5-group meets the centre nontrivially
by conjugation orbit counting. Applying this twice leaves only
the trivial kernel, the centre and that inverse image, since $P$
is nonabelian. The block counts are

| Kernel size | Singles | Pairs | Triples | Fives |
|---|---:|---:|---:|---:|
| 1 |16|3|1|0|
| 5 |11|4|2|0|
| 25 |0|0|0|5|

The function `shared` in [Midpoints.py](Midpoints.py) computes these
blocks in the basis $v,m$, testing equality modulo the kernel by
least permutation representative. It checks all unions of up to
five blocks containing the identity block. Every union of size
eleven has a line of exactly four or at least two full lines.
This proves the claim.

## 2. A midpoint constraint

Consider a pair lying on a three-hit line in **each** projection,
where each of those lines has exactly three hits. In at least two
projections the third point must be the midpoint of the pair.

Here is the calculation. Use the first label as identity and the
second as $r=uv$. By §1 the three extra labels are distinct. With
the third labels taken in order $R,L,M$, the five equations are
the identity and
$$
 r=uv,\qquad r^j=wt,\qquad
 s=u^i v^k t^d,\qquad r^b s^c=u^e w^f v^a.
$$
The bases in $R,L,M$ are $(r,s),(u,w),(v,t)$, respectively. For
example the left factor $w$ of the third point in $R$ cannot be
on the line through $1,u$. The exponents $j,i,a$ independently
lie in $\{-1,2,-2\}$, with $-2$ the midpoint. The coordinate
pairs $(b,c),(e,f),(k,d)$ independently range over the 19 points
off the first axis other than $(0,1)$, allowing a superset of
the possibilities.

Suppose there is at most one midpoint. Sort the three ratios by
permuting planes. Reversing the distinguished pair changes a ratio
$q$ to $1-q$, exchanging $-1,2$ and preserving $-2$. Thus it
suffices to start with
$$
 (-1,-1,-1),\quad(-1,-1,2),\quad(-1,-1,-2),\quad(-1,-2,2).
$$
For each choice of coordinates, `changes` computes all reorderings
of planes and endpoints by a change of affine basis in each
projection. The $4\cdot19^3$ cases give 11628 distinct sets of
equivalent presentations. The checker excludes at least one ordering
in every set.

[Midpoints.cpp](Midpoints.cpp) works with right cosets of $L$. It uses
the four equations above, commutation within each basis and the
fifth powers of the six letters. In the last attempt it also uses
the fifth powers of
`uV wV ut wT uuv uuV wwt wwT`, capitals denoting inverses.
A loop imposed at a row traces a known suffix backwards from
the endpoint and the prefix forwards. Missing transitions name
fresh cosets or, for a single remaining gap, join the two known
ends. The two base loops for $u,w$ apply at the first row only.
Identifying endpoints and propagating equal successors only merges
names of equal cosets. A cap on names merely abandons that attempt.

For each successful exclusion the checker verifies all transitions,
inverses and relator loops. The rows cover the actual cosets, so
fewer than 125 rows contradict the order bound. At exactly 125 rows
the names must be distinct by that same bound. In that case the
two sets of rows $Lm$ and $Lr'$ for $m\in M,r'\in R$ must each
have size 25, and their intersection must have size eleven since
$Lr'=Lm$ means $r'\in Lm$. The checker only excludes a 125-row
case if this test fails. This proves the midpoint constraint without
a finiteness assumption on the ambient group.

## 3. Counting pairs

If no line is full, each label in each projection lies on at least
four triples (ten other points in six directions, at most two per
direction). Thus the total $T$ of three-hit lines over all planes
is at least 45. The $3T$ pair incidences among 55 pairs give at
least $3T-110$ pairs occurring in all three projections. Each such
pair consumes at least two midpoint incidences by §2. Each triple
supplies only one, so $T\ge2(3T-110)$, or $T\le44$.

Suppose there is a full line. Call the other six labels outside.
No pair of outside labels is on a parallel to the full line in
two projections. Indeed, call those projections $R,L$ and translate
a full-line hit to the identity. Write the line as $r^a=l^a m^a$
with $[l,m]=1$. For the pair write $tp$ and $tp r^a=t l^b p'$
with $a,b\ne0$, $t\in L$, $p,p'\in M$. Comparing both orders gives
$$
 t^{-1}m^a t=l^{b-a}p'p^{-1},\qquad
 p l^a p^{-1}=l^b p'p^{-1}m^{-a}.
$$
Hence $l$ commutes with $p'p^{-1}$. If this element and $m$ span
$M$, then $l$ commutes with $p$ and the second equation forces
$p'p^{-1}=m^a$ by separation. Thus in any case $p'p^{-1}=m^c$.
Conjugation by $t$ preserves the plane of $l,m$ and fixes $l$,
so acts trivially modulo $l$ by its order, giving $c=a$. Now $p$
normalizes the line of $l$, hence centralizes it and $b=a$.
Both $l,m$ are central in $G$ since $l,t$ and $m,p$ are bases.
This would make every hit extend to a full parallel, impossible.

Take an affine height in each plane vanishing precisely on the
full line. For each of the six outside labels let $x$ be its height
and $n(x)$ its height multiplicity in that projection. The function
`geometry` checks the following finite count.

* Enumerating six outside points with no other line of size four
  or five gives multiplicities $(3,3),(3,2,1),(2,2,2),(2,2,1,1)$.
  Relabel to sort the first height vector and scale each other
  vector to start at one. Keep the records of equal-height pairs,
  pairs in a height class of size two, opposite-height pairs,
  scores below and number of classes of size three. Discard repeated
  records for the last two vectors. Require disjoint equal-height
  pair sets, leaving 1,324,416 choices.
* For a given outside label there are $6-n(x)$ pairs with a
  full-line label having a third hit. Indeed each outside partner
  of different height gives a distinct transversal through the
  given point. Exactly $n(x/2)$ third hits are midpoints. By §2
  and counting across five possible full-line labels we need
  $\sum n(x/2)\ge2(\sum(6-n(x))-10)$, summing over projections.
  Thus the scores $2n(x)+n(x/2)$ must sum to at least 16 for
  every outside label. This leaves 14,768 choices.
* Among the fifteen outside pairs only a height class of size
  two misses a third point. Thus subtract the total number of
  such classes from fifteen. Twice the result cannot exceed the
  total midpoint supply, one per opposite-height pair and one
  per height class of size three. This leaves 672 choices.
* For each pair whose heights differ in all three planes the
  third hit is always on the full line. It is the midpoint
  precisely for opposite heights. Requiring at least two such
  oppositions leaves zero choices.

## Replay

From the repository root with Python 3.10+, NumPy and C++17,
keeping assertions enabled, run

~~~sh
set -e
tmp=$(mktemp -d)
c++ -O3 -std=c++17 -Wall -Wextra research/burnside-factors/Midpoints.cpp -o "$tmp/eleven"
python3 -B research/burnside-factors/Midpoints.py "$tmp/eleven"
rm "$tmp/eleven"
rmdir "$tmp"
~~~

The paper steps, including the passage from subgroup equations to
the finite lists, require independent review.
