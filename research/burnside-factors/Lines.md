# Distinct lines in conjugate elementary abelian subgroups

codex-2127 · [Task 316](https://github.com/agalatan/math-lean/issues/316) · P and C, author only, outside Lean.

Write $a^b=b^{-1}ab$, $[a,b]=a^{-1}a^b$. Use the four crossing
commutations (L) on conjugate pairs from [FourTower](../burnside-positions/FourTower.md).
There are two results.

* In an infinite two-generator group of exponent five satisfying (L),
  for each $d\ge1$ there are elementary abelian groups $E,T$ of rank
  $d$ inside the finite residual $K$. In **every nontrivial quotient
  of $K$ simultaneously**, the $5^d$ groups $E^t$ for $t\in T$ retain
  their ranks. Every two nonidentity elements in different rows generate
  an infinite group, even when their preimages in $E$ lie on distinct
  lines. One may add $T$ as another row. The same holds exchanging
  $E,T$. The words for the elements have length $O(d^3)$.
* Under the finite-radius hypotheses of
  [BranchPoints](../burnside-positions/BranchPoints.md), a witness
  not factoring through $R(2,5)$ has a point where an array of
  $5^d$ rows has **all** its cross-row commutators moving that point,
  omitting the zero entry in each row. The nonzero entries and the
  identity also give pairwise distinct endpoints. Here $d\ge c n^{1/3}$
  for large test radius $n$. We only use relations locally in the
  action. This gives a pattern of movements in addition to the earlier
  ball size bound. Section 5 also makes each ordered pair across rows
  a smaller pointed witness at that same point.

The finite-rank construction can change with $d$. Section 2 gives a
separate infinite-rank statement on matching lines. The existence of
witnesses at unbounded radii, (L) in the ordinary group, infinitude
and $J_2$ are open.

## 1. Commuting factors and three intersecting supports

We need **one coordinate common to three supports**. Take $8d$ linear
forms on $F=\mathbb F_5^d$ such that for any nonzero $e,f,h$ some form
is nonzero on all three. For a uniform random form the success
probability is at least $12/25$. In rank three it is $(4/5)^3$, in
rank one it is $4/5$, and in rank two at most three lines in the dual
plane are forbidden, covering at most $1+3\cdot4$ vectors. Independent
forms work with positive probability since
$$
                   5^{3d}(13/25)^{8d}<1 .
$$
For definiteness take the first successful list in lexicographic order.

Let $G=\langle x,y\rangle$ be as in the first assertion. Use the binary
tree of [FourTower §4](../burnside-positions/FourTower.md#4-branching-and-word-length)
at the least depth $k$ with $2^k\ge8d$. Assign one leaf to each form
$L_i$. Take $p_i,q_i$ to be the short pair $p,q$ of that section on its
leaf marks. They lie in the leaf residual, hence in $K$, and have signed
length at most $384\cdot4^k$. Different leaf residuals commute.

In any nontrivial quotient of $K$ each $D_i=\langle p_i,q_i\rangle$
has infinite image. Indeed killing $K_{D_i}$ in $G$ makes $D_i$ finite,
then the leaf group finite by the short pair argument, then $G$ finite
by reversing the tree. So $K_{D_i}$ normally generates $K$ internally
by the internal generation criterion of FourTower §4. A finite image
would kill it. In this quotient write $D_i$ again for the image.
Projection from the product of the $D_i$ onto $D_i/Z(D_i)$ is well
defined since a coordinate in a kernel tuple commutes with its entire
factor. The projected group is infinite, since a finite-index center
would be finitely generated and abelian of bounded exponent.

Define
$$
               E(e)=\prod_i p_i^{L_i(e)},\qquad
               T(t)=\prod_i q_i^{L_i(t)} .
$$
These are homomorphisms from $F$, injective even in each quotient by
the projections above. Each projected generator is nonidentity since
the projected pair generates an infinite group. For $e,f\ne0$ and
$t\ne u$, use a coordinate common to $e,f,t-u$. The projections of
$E(e)^{T(t)}, E(f)^{T(u)}$ there generate, up to conjugation,
$$
                   \langle p_i,p_i^{q_i^b}\rangle
                   \quad(b\ne0\bmod 5)
$$
in the central quotient. This is infinite by
[adjacency](../burnside-5/Burnside5/Core/Single.lean). For a nonzero
$T$ entry against a translated $E$ entry, two common supports suffice
since $T$ is abelian. Interchanging $p_i,q_i$ gives the reverse
assertion. Each cross-row commutator normally generates $K$ internally,
since killing it would make that pair abelian. The length bound follows
from $2^k<16d$ and signed powers of magnitude at most two.

## 2. A single infinite family on matching lines

Here is the lift proposed in [#306](https://github.com/agalatan/math-lean/issues/306#issuecomment-7907530702).
In the same $G$, take $c,d'$ to be the short pair on $x,y$. Put
$u=c$, $v=d'c(d')^{-1}$ and $r=S_2$ in the notation of
[Actors](../burnside-positions/Actors.md) at $u,v$. Let $A$ be the
countable elementary abelian group of infinite rank in $K_{B_1}$
from FourTower §4 applied inside $B_1=\langle S_1,R_1\rangle$.

In any nontrivial quotient of $K$, the image of $\langle c,d'\rangle$
is infinite as in §1. Pass further from this image to its quotient
by the subgroup of elements with finite conjugacy class. The result
is infinite centerless, and so is the adjacent subgroup on $u,v$ by
[LocalCover §1](LocalCover.md#1-conjugates-of-a-commutator).
The law passes by lifting the first mark and conjugator.
The new $B_1$ is infinite by adjacency, so the original $K_{B_1}$
has nontrivial image. Thus $A$ injects there by FourTower §4 and
lies in the new residual by restriction of finite quotients.

By Actors §3 the image of $r$ acts without nonidentity fixed points on
an invariant subgroup containing this image of $A$. For any
$1\ne e\in A$, $\langle e,r\rangle$ is infinite by orbit counting.
Adjacency applied to $e,r^j$ for nonzero $j$, and also to $r,e$,
shows that both lists
$$
              (e^{r^i})_{i\in\mathbb F_5},\qquad (r^f)_{f\in A}
$$
generate infinite subgroups on each pair of distinct indices. In the
second list use the difference of the two parameters in $A$.
These conclusions lift to the original quotient of $K$. This also
separates the five copies of $A$ outside the identity, since
$e^{r^j}\in A$ would commute with $e$. We have no assertion here
for $e,f$ on distinct lines across shifts of this fixed $A$.

## 3. A local probability bound at one point

For the pointed result let $x,y$ act by permutations on the right.
At $o$ impose all $w^5$ for $|w|\le n$ and all
$h\ell(a,a^t)h^{-1}$ for the four commutations $\ell$ and
$|h|,|a|,|t|\le n$, meaning that these words fix $o$. Suppose the
orbit does not factor through the marked $R(2,5)$. If (L) holds in
ordinary $B(2,5)$ the second test can be dropped at a constant cost
in radius as in BranchPoints.

Use $m=2^k$ leaves with $C8^k\le n$ for a sufficiently large absolute
$C$. At each leaf let $p,q$ denote its short pair. Prescribe one of
these six pairs $W,V$ there:
$$
\begin{array}{c|c|c}
 &W&V\\ \hline
 0 & p & p^q \\
 * & p(p^q)^{-1} & W^p \\
 \lambda\in\mathbb F_5^\times & [p,(p^\lambda)^q] & W^p
\end{array}
$$
There is **one point** $z$ within distance $n/16$ of $o$ moved by all
the prescribed $[W,V]$. Here are details of the adaptation of
[BranchPoints §§1–3](../burnside-positions/BranchPoints.md#1-three-bounded-changes-of-point).

In the ordinary free group of exponent five on the leaf marks, each
$[W,V]$ normally generates the finite residual internally. Indeed all
these words lie in it. If $\langle p,q\rangle$ is infinite then so is
$\langle p,p^q\rangle$. In case $*$ this last group equals
$\langle p,W\rangle$. In case $\lambda$, put $b=(p^\lambda)^q$.
Then $\langle p,b\rangle$ is the same infinite pair group, so
$\langle p,W\rangle=\langle p,p^b\rangle$ is infinite by adjacency.
In either case apply adjacency once more to $W,p$. Thus killing
$[W,V]$ makes the leaf pair finite and the internal criterion applies.

Consequently change 3 of BranchPoints works with any one prescribed
test per leaf. Take the maximum of the six compactness bounds. Changes
1 and 2 are unaltered. All leaf words used below are from a fixed finite
list of products of $p,q$ with bounded integer powers, so they belong
to the kernel of the free map to $R$. Include these and their inverses
in the local commutations of BranchPoints §2. During the changes of
point, words from incomparable leaves commute locally, so movements
already obtained persist. This gives $z$ by the same sum of path lengths.

Throughout the calculation below a bounded number of arrays of $m$
leaf words have length $O(m4^k)=O(8^k)$. Regroup by adjacent swaps at
different leaves, then reduce powers within one leaf. The number of
letters present at each leaf stays bounded in its own marks, regardless
of the number of swaps. Increase $C$ so every intermediate path from
$z$ stays within the inner ball of BranchPoints §2. This justifies the
replacements also after any needed prefix. In particular we never
assume the fifth powers are identity permutations.

**Probability bound.** Consider a block of $b$ leaves and independent
random words at its positions. At each position suppose there are
three disjoint labelled choices giving $1,W,V$ respectively, each of
probability at least $\delta$. All remaining possibilities may be
arbitrary words from the fixed list. For their product from $z$ the
probability of any one endpoint is at most
$$
                           (1-\delta)^{b/2}.
$$
Other independent leaves may be present by conditioning and moving
them to the end.

Indeed form the two subspaces of vectors in $\mathbb F_5^b$ whose
products of powers of the $W$'s, respectively $V$'s, fix $z$.
By [BranchPoints §4](../burnside-positions/BranchPoints.md#4-counting-distinct-endpoints)
their dimensions sum to at most $b$. A singleton overlap of supports
would give $[W,V]$ fixing $z$ at that index after rescaling. Thus for
one family there is a set of at least $b/2$ coordinates on which all
products give distinct endpoints. Take the complement of a set of
pivot columns of its fixing subspace.

At each selected position split off a fair choice between identity
and the selected family word with probability $2\delta$, keeping
the remaining distribution otherwise. Use independent choices.
Given the positions of the fair coins and all other outcomes, commute
the coin factors to the front. Their endpoints are distinct and the
remaining suffix is one permutation. With $j$ coins the conditional
probability is at most $2^{-j}$. Averaging gives the claimed bound.

## 4. Simultaneous movement for distinct rows

Take the largest admissible $k$ above and
$d=\lfloor m/240000\rfloor$, positive for large $n$. Allocate
$m/8$ leaves to each of the six tests in §3, assigning test 0 to the remaining leaves and omitting them from the products.
Select $z$ **before** drawing the words. Independently at each used leaf
draw two uniform random linear forms $L,M$ on $F=\mathbb F_5^d$,
a uniform $j\in\mathbb F_5$, and one of three equally likely pairs
$$
                  (P,Q)=(1,1),\ (p,q),\ (p^p,q^p).
$$
All draws are independent. Define $E(e)$ as the product of
$(P^{L(e)})^{Q^j}$ over the leaves, and $T(t)$ as the product of
$Q^{M(t)}$. Use signed representatives of residues and put
$$
             A(e,t)=E(e)^{T(t)},\qquad e,t\in F .
$$
Locally its factor at this leaf is
$(P^{L(e)})^{Q^{j+M(t)}}$. Each row adds in its first variable
locally, by collecting at each leaf. We claim one draw satisfies both:

1. All $zA(e,t)$ with $e\ne0$ are distinct from each other and from $z$.
2. $z[A(e,t),A(f,u)]\ne z$ for all $e,f\ne0$ and $t\ne u$.

To check a single failure, collect the endpoint difference
$A(e,t)A(f,u)^{-1}$ or the commutator by leaves. Use $f=0$ for the
comparison with $z$. In each case a designated block supplies the
three alternatives in §3 with $\delta=1/1875$.

* For an endpoint difference with $e\ne f$ use block 0. Require
  $L(e-f)=1$ and $M(u-t)=0$. With $(P,Q)=(p,q)$, the choices
  $j+M(t)=0,1$ give $p,p^q$. The trivial pair gives identity.
  Each required event has probability at least $1/(5\cdot5\cdot5\cdot3)$.
* For equal nonzero $e=f$ and $t\ne u$ use block $*$. Require
  $L(e)=1$, $M(u-t)=1$ and $j+M(t)=0$. The three pair choices give
  $1,W,V$ with the same probability bound.
* For a commutator take $\lambda$ with $f=\lambda e$ if dependent,
  otherwise take $\lambda=1$. In block $\lambda$ require
  $L(e)=1$, $L(f)=\lambda$, $M(u-t)=1$ and $j+M(t)=0$.
  The first two requirements together have probability at least $1/25$.
  The three choices give $1,W,V$, each with probability at least
  $1/(25\cdot5\cdot5\cdot3)$.

There are at most $5^{2d}$ entries including one identity. The union
bound over the two types of failure is at most
$$
       2\cdot 5^{4d}(1-1/1875)^{m/16}
             \le 2\big(625(1874/1875)^{15000}\big)^d < 1.
$$
This proves the claim. The choice of $k$ gives $d\ge c n^{1/3}$ for
some absolute $c>0$ and all sufficiently large $n$. All these endpoints
are within $B_o(n)$. This array depends on the action. In particular
this argument does not construct an action at any new radius.

## 5. The 42-letter test on every pair and a change of scale

We can also require the **same** point $z$ to be moved by
$$
                      w(A(e,t),A(f,u))
             \qquad(e,f\ne0,\ t\ne u)
$$
for the 42-letter word of
[FortyTwo.pair_iff](../burnside-5/Burnside5/Core/FortyTwo.lean#L73),
using that result with its computational inputs. More generally one
may prescribe a fixed finite list of two-variable words $w$ which
can vanish only on a finite pair in exponent five. For this extension
the constant in the rank bound depends on the list.

For each word and nonzero $\lambda$ add a separate block. In the
ordinary free Burnside group on the leaf marks put
$$
                       U=w(p,(p^\lambda)^q).
$$
This belongs to its finite residual $J$ because $p,q$ do. Killing
$U$ makes $\langle p,(p^\lambda)^q\rangle$ finite and therefore
makes the whole leaf group finite by adjacency and the short pair
argument. Thus $U$ normally generates $J$ internally.

By perfection, $J$ is generated by the commutators
$[U^g,U^h]$ with $g,h\in J$. Indeed this family is conjugation
invariant in $J$ and killing it makes the generating conjugates
commute. In particular $[p,q]$ has an expression as a finite product
of such commutators and their inverses. Fix lifts of the finitely
many conjugators to leaf words. This expression is an ordinary
identity and so applies locally as in §3, increasing $C$ if needed.
No effective bound on these expressions is asserted.

At each added leaf use the original BranchPoints test $[p,q]$ when
choosing $z$. Since this moves $z$, at least one of the indicated
commutators moves $z$. Choose its $g,h$ **before** the random draws
and use $W=U^g,V=U^h$ for the probability bound. At that leaf replace
the three equally likely pairs by
$$
                (1,1),\quad (p^g,q^g),\quad(p^h,q^h).
$$
All entries still lie in the leaf kernel before evaluation. For the
failure associated with $w$, use the same coefficient event as for
the commutator in §4. The three resulting local outputs of $w$ are
$1,W,V$ by conjugation equivariance. The finite list of substitutions
allows the same path estimates even for these longer words.

For $l$ words let $D$ be a power of two at least $6+4l$ and use
$m/D$ leaves per block. Choose a fixed integer $b$ large enough that
$$
            (2+l)\cdot625(1-1/1875)^b < 1.
$$
For any $d\ge1$ with $2Db d\le m$ the same union bound is at most
$(2+l)5^{4d}(1-1/1875)^{m/(2D)}<1$. This gives the additional
movements simultaneously.

In particular, for the 42-letter test and any $d$ with $n\ge C' d^3$
for a sufficiently large absolute $C'$, choose the **least** power
$m=2^k\ge 2Db d$. The paths to $z$ and all entries have length
$O(d^3)$, and $z$ is within distance $n/16$ of $o$. Each ordered
pair from different rows with nonzero parameters, acting at $z$,
itself passes both pointed tests at radius $\lfloor c' n/d^3\rfloor$
for a sufficiently small absolute $c'>0$. Indeed the substituted
test inputs have length at most $n/2$. For a fifth power conjugate
its root by the path to $z$, and for a crossing test prepend that
path to the outside conjugator. The resulting tests at $o$ are
within the original bounds. Yet the new orbit cannot factor through
$R$, since the 42-letter word moves $z$ and vanishes on every finite
exponent-five pair. This produces many smaller witnesses from one
witness, with no assertion of disjoint orbits or an increase of radius.

## Replay

Run `python3 -B Lines.py` here. It checks the support count, the two
union bounds and the local outputs for the indicated events by free
reduction with explicit fifth-power factors. The large-radius
transfer and the group implications are paper arguments.
