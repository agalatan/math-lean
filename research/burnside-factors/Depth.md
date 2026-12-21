# Small pointed actions need large simple factors

codex-2127 · [Task 413](https://github.com/agalatan/math-lean/issues/413) · **P and C**, author only, outside Lean. External inputs are specified below.

Let $D=C_5*C_5$, $N=D^5$, $B=D/N$ and $R=R(2,5)$. Work in
$$
             M=\ker(D\to R),\qquad K=M/N .
$$
Use the [based subgroups](Syllables.md) $Q_n=\langle v^5:\ell(v)\le n\rangle$
with reduced syllable length in $D$. A witness here is a **transitive**
action of $M$ of degree $m>1$ with $Q_n$ fixing a specified point.
It need not come from a quotient of $B$. All logarithms are base two.

* A finite witness with solvable image has $m\ge 2^{2^{\Omega(n)}}$.
* For any fixed $b>0$, if $m\le 2^{bn}$, then for all sufficiently
  large $n$ **every nontrivial primitive block quotient** has a
  nonabelian composition factor of order
  $\Omega_b(n/(\log n)^3)$. This includes the action itself if primitive.
* If $B$ is infinite, at every sufficiently large radius there is
  a primitive witness of degree $O(n4^n)$ in which the fixed word
  $p q^{-1}$ of [Triangle, row F](Triangle.md#2-two-markings-and-a-replay-with-small-coordinates)
  moves the specified point. Conversely, even witnesses without
  that last requirement at unbounded radii imply infinitude.

The first two conclusions restrict the search in the third. We have
no construction at unbounded radii and no decision of infinitude or
$J_2$. In particular the row F conclusion uses its finiteness criterion
and does not automatically transfer to row J.

## 1. Simultaneous projections at a bounded radius

We use that $K$ is perfect and $R$ finite, as in
[Sections §1](Sections.md#1-subnormal-subgroups). Let $\delta$ be an
upper bound on the syllable diameter of $R$. Take the
[incidence graph over R](Persistence.md#3-two-maps-on-the-same-loops),
whose fundamental group is $M$. A shortest path tree from $1$ has
point distances at most $2\delta$ and orbit vertex distances at most
$2\delta+1$, in edges. Thus $M$ has a finite free basis $X$ of
non-tree edge loops of syllable length at most $l=2\delta+1$.
Indeed each loop has at most $4\delta+2$ edges, and each two-edge
step between points costs at most one syllable.

**Abelianization.** At $r_0=3\delta+1$ the projection of $Q_{r_0}$
onto $M_{\rm ab}$ is onto. In fact $M=NM'$ by perfectness. For
$g$ a representative of length at most $\delta$ and $h\in M$,
$$
 [(gh)^5]=[g^5]+\sum_{i=0}^4[g^{-i}hg^i]\quad\text{in }M_{\rm ab}.
$$
The sum depends additively on $[h]$. Thus $[g^5]$ and $[(gx)^5]$
for $x\in X$ suffice to span the images of all fifth powers.

**Simple quotients.** Fix an integer $s\ge2$ and take one map per
distinct kernel among epimorphisms $M\to S$ to nonabelian simple
groups of order at most $s$. This is a finite list since $M$ is
finitely generated. Put
$$
                   r=\max\{r_0,(3s-2)l\}.
$$
Then $Q_r$ maps onto the **full product** of these groups together
with $M_{\rm ab}$.

First, in each $S$ every element has a lift of $X$-length at most
$s-1$, by a shortest path. Its fifth power therefore belongs to
the image of $Q_r$. These powers generate $S$, since otherwise
simplicity would give exponent dividing five and a finite $5$-group.

Now suppose the images on a pair of factors form a proper subgroup
of the product. A subgroup projecting onto both simple factors
is either full or the graph of an isomorphism, by intersecting with
the factors. Identify the targets along this isomorphism, so that
the maps $\alpha,\beta$ agree on $Q_r$. The kernel of $\alpha$
has Schreier generators of $X$-length at most $2s-1$, using shortest
representatives. For such a generator $u$ and each $y\in S$, lift $y$
under $\beta$ to $z$ of $X$-length at most $s-1$. Agreement on
$(uz)^5,z^5$ yields
$$
                        (\beta(u)y)^5=y^5 .
$$
The elements $t$ satisfying $(ty)^5=y^5$ for every $y$ form a normal
subgroup of $S$, by composition of left translations and conjugation.
This subgroup is proper by taking $y=1$ and using that $S$ does
not have exponent five. Hence $\ker\alpha\le\ker\beta$, contradicting
distinct kernels.

Pairwise fullness suffices by induction. A proper subdirect product
with the last simple group would be the graph of a surjection from
the product of the preceding factors. Their images are commuting
normal subgroups, so only one can map nontrivially. Finally, the
commutator subgroup of the joint image maps onto the perfect product
and trivially to the abelian part. The abelianization assertion
finishes the proof.

## 2. Iterating at linear cost

Use either just the abelian projection at $r=r_0$ or the full joint
projection at the indicated $r$. For each $x\in X$ choose $c_x\in Q_r$
with the same projection. Define an endomorphism of the free group
$M$ by $\phi(x)=c_x^{-1}x$. Its image lies in $M'$ and in every
included simple kernel. For all $d\ge1$ put
$$
 C=2(\lfloor 5r/2\rfloor+\delta+1),\qquad n_d=r+C(d-1).
$$
For every $d\ge1$ we have
$$
          x\phi^d(x)^{-1}\in Q_{n_d}\qquad(x\in X).
$$

Here is the bound on conjugating prefixes, independent of how many
powers were used in $c_x$. Spell $c_x^{-1}x$ by a product of based
fifth powers followed by the tree loop of $x$. Rewrite this path in
$X^{\pm1}$, recording the non-tree edges, with no free reduction
required. Each prefix of the resulting spelling reads the original
path up to a vertex and then returns in the tree. Before returning,
discard complete initial fifth powers by left multiplication from
$Q_r$. On the current fifth-power loop one can read to the vertex
from either end, since traversing the whole loop on the left also
belongs to $Q_r$. This costs at most $5r$ edges. On the final tree
loop of $x$ even the entire path costs at most $4\delta+2\le5r$ edges.
The tree return adds at most $2\delta+1$ edges. Consequently each
prefix has the form $h g$ with $h\in Q_r$ and
$\ell(g)\le\lfloor5r/2\rfloor+\delta+1$.

The case $d=1$ holds by choice. For the step write
$\Delta(w)=w\phi^d(w)^{-1}$. Then
$$
 \Delta(uv)=u\Delta(v)u^{-1}\Delta(u),\qquad
 \Delta(x^{-1})=x^{-1}\Delta(x)^{-1}x.
$$
Thus $\Delta(\phi(x))$ is a product of signed generator errors
conjugated by the above prefixes, using the prefix **after** an
inverse letter. Conjugation by $g$ costs at most $2\ell(g)$ in
root length, and $h$ already belongs to the enlarged subgroup.
Multiplying on the left by $c_x$ proves the induction step.

It follows that for every **normal** subgroup $U$ of $M$ containing
$\phi^d(M)$ we have $M=Q_{n_d}U$, by projection of the basis. We
do not require normality of $Q_{n_d}$ or of $\phi^d(M)$. In particular
$$
                 M=Q_{n_d}M^{(d)}
$$
for the derived series starting at $M^{(0)}=M$. More generally if
an action has $Q_n$ fixing its base point and $n\ge n_d$, and its
homomorphism kills $\phi^d(M)$, the entire group fixes that point.

**Constants.** [Depth.mjs](Depth.mjs) gives $\delta=1078$ using the
external [HWW table](../burnside-5/notes/HWW.md) and its
[collector](../burnside-pentagon/collect.mjs). For each leading
coordinate it constructs a word for each nonzero digit, allowing
arbitrary later digits. These suffice by triangular correction,
since multiplying by such a word adds that digit and leaves earlier
coordinates unchanged. The sum of the 34 worst lengths bounds the
diameter. The script re-evaluates every witness. Run from the root

~~~sh
node research/burnside-factors/Depth.mjs
~~~

For abelian projection alone this gives $r_0=3235$, $C=18332$.

## 3. Depth needed to eliminate a finite image

Let $H$ be a finite group. Say its cost is at most $d$ if every
map $M\to H$ kills $\phi^d(M)$. Costs pass to subgroups, combine
by maximum for direct products and add in extensions. For the last
rule, precompose first with enough iterations to land in the kernel,
then apply the bound there. Abelian groups cost at most one.

We use the external bound of Huppert recalled in
[M. F. Newman, *The Soluble Length of Soluble Linear Groups*, Math. Z. 126 (1972), p. 59](https://gdz.sub.uni-goettingen.de/download/pdf/PPN266833020_0126/PPN266833020_0126.pdf#page=66).
A solvable linear group of degree $e$ has derived length at most
$1+7\log e$. A finite solvable primitive group of degree $m>1$
has a regular elementary abelian normal subgroup of order $p^e=m$.
Indeed a minimal normal subgroup is elementary abelian and
transitive by primitivity, hence regular by commutativity and
faithfulness. Its point stabilizer acts faithfully by conjugation
on that subgroup, hence embeds in $\mathrm{GL}(e,p)$. So the
cost is at most $2+7\log\log m$, even using just abelian projection.
Any nontrivial transitive action has a nontrivial primitive quotient
by taking a maximal proper block system, allowing singleton blocks.
Applying §2 to that quotient proves the doubly exponential bound.

Now use the joint projection of §1. Assume all nonabelian composition
factors of $H$ have order at most $s$. This condition passes to
sections, by intersecting a composition series with a subgroup
and refining, then passing to quotients. The cost is at most
$\log |H|$. In fact the image of any map $M\to H$ strictly shrinks
on precomposition with $\phi$ whenever nontrivial. Take a simple
quotient of the current image. Its composite from $M$ is an
epimorphism covered by §1, including the abelian case. This argument
does not require the image of $\phi$ to be characteristic.

**Permutation bound.** Put $a_s=(1+\log s)^2$. Uniformly for groups
with the above factor bound, the cost of a permutation group of
degree $m\ge2$ is
$$
 O(a_s\log m),\qquad
 O(a_s(1+\log\log m))\quad\text{if primitive}.
$$

We give details to control the dependence on $s$. A finite group
with trivial solvable radical embeds by conjugation in the
automorphism group of its socle, the product of its minimal normal
subgroups. Indeed these minimal normal subgroups are direct products
of nonabelian simple groups. To see the direct product description,
a minimal normal subgroup is characteristically simple. The orbit
under its automorphisms of a minimal normal subgroup of its own
generates it, and distinct such subgroups commute. In the nonabelian
case the center is trivial, giving a direct product and making each
factor simple. The centralizer of the socle is normal and a nontrivial
one would contain a minimal normal subgroup, impossible by trivial
center.

If the socle has $t$ simple factors, conjugation permutes them.
The kernel embeds in a product of $\mathrm{Aut}(S_i)$. A group
of order at most $s$ needs at most $\log s$ generators by successive
doubling. Hence $|\mathrm{Aut}(S_i)|\le s^{\log s}$. Each coordinate
image is a section of the original group, so the kernel costs at
most $a_s$ by the log order bound. It remains to pay for a permutation
group of degree $t$.

For a primitive group of degree $m$, write $x=\log m$.

* If the solvable radical is nontrivial there is a minimal abelian
  normal subgroup, giving the same affine description as before,
  now with possibly nonsolvable stabilizer. Pay one for translations
  and at most $1+7\log x$ for the solvable radical of the linear
  stabilizer. Its radical-free quotient has at most $x^2$ simple
  socle factors by $|\mathrm{GL}(e,p)|\le p^{e^2}$.
* Otherwise each minimal normal subgroup is transitive. There are at
  most two, since the centralizer of a transitive group acts freely,
  and any second minimal normal subgroup already fills that centralizer.
  For one such product of $u$ simple factors its point stabilizer has
  index $m$ and contains no whole factor by faithfulness. If $v$ of
  its coordinate projections are proper, they cost index at least
  $2^v$. On the other $u-v$ coordinates the projection is subdirect,
  hence a product of diagonal groups on disjoint blocks. This follows
  by adjoining one factor at a time as in §1, with a graph identifying
  the new factor with a previous one. No singleton block is possible.
  All $u$ factors are isomorphic, by minimal normality. The kernel
  of projection onto the proper coordinates maps to a normal subgroup
  of the subdirect product. Its quotient there is a section of a
  product of proper subgroups of the simple group, so cannot have
  that simple group as a composition factor. Thus the kernel maps
  onto the whole subdirect product, and a singleton would put a
  whole factor in the stabilizer. The diagonal blocks now cost
  index at least $2^{(u-v)/2}$ in addition to $2^v$. Hence $u\le2x$
  and $t\le4x$.

In both cases the cost is at most $a_s+2+7\log x$ plus the cost
of a permutation group of degree $t\le4x^2$, omitting that term for
$t\le1$. Prove the general bound $C_0 a_s\log m$ by induction.
For intransitive groups take the maximum on orbits. For imprimitive
groups with blocks of size $b$ use the sum of the bounds at $b$
and $m/b$, since the kernel embeds in a product of block actions.
For primitive groups with $x\ge32$ use
$\log t\le2+2\log x\le x/2$ when $t>1$. The extra cost fits in
$C_0 a_s x/2$ for a sufficiently large absolute $C_0$. Smaller
degrees are covered by increasing $C_0$ using the log order bound.
Substituting the general bound back into the primitive estimate
proves the sharper assertion.

**Application.** Apply this to any nontrivial primitive quotient
of a witness. Let $s$ be the maximum of two and the orders of its
nonabelian composition factors. By §2, since $r,C=O(s)$, we get
$$
                 n=O(s(1+\log s)^2(1+\log\log m)).
$$
For $m\le 2^{bn}$ the advertised bound follows by separating $s>n$
from $s\le n$. In particular the factor bound concerns the actual
composition factors of each primitive image. It is not a bound on
the degrees of their smallest permutation representations.

## 4. Obtaining the moving word after passage to blocks

If $B$ is finite then $N=M$ and $Q_n=M$ eventually by finite generation.
If $B$ is infinite, $Q_n\le N<M$ for every $n$. Choose a basis
element outside $Q_n$ and read it and the generating powers of $Q_n$
in the action on $Q_n\backslash M$, using the basis $X$. Rewriting
each power costs at most $10n$ letters by the tree paths, and there
are at most $2\sum_{j=1}^n4^j$ nonempty roots. On the visited points,
each basis letter gives a partial injection, including the forced
edges from inverse letters. Complete each injection to a bijection.
Freeness gives an action on these $O(n4^n)$ points. They are still
reachable from the base, the powers still close, and the missing
basis element still moves it. Pass to any nontrivial primitive block
quotient. A given moving word might cease to move the original point.

Let $w=pq^{-1}$ for row F. By [Triangle §2](Triangle.md#2-two-markings-and-a-replay-with-small-coordinates)
it belongs to $M$, and killing it normally in $B$ gives a finite
group. Indeed in that quotient $p=q$, so the substituted
[SecondFortyTwo word](../burnside-5/Burnside5/Core/SecondFortyTwo.lean)
vanishes on a generating pair. By
[JI.single_relation](../burnside-5/Burnside5/Core/JIWord.lean)
its image normally generates $K$ inside $K$.

Consequently each element of $X$ is a product of an element of
$N$ and finitely many $M$-conjugates of $w^{\pm1}$. These are
fixed expressions. For all sufficiently large $n$ their initial
$N$-parts lie in $Q_n$. At least one of the conjugates must move
the base point of any nontrivial transitive witness, including
the primitive quotient. Thus $w$ moves a point reached by some
conjugator $g$ on a **fixed finite list**. That point passes radius
$n-2\ell(g)$ by conjugation of the roots. Starting a constant number
of levels higher absorbs this loss without changing the order of
the degree bound. This establishes the assertion at the requested
radius, with no numerical claim about the shift constant.

In particular the new stabilizer $L\le M$ contains $Q_n$ but has
$Lp\ne Lq$. Here $Lp,Lq$ are cosets in $D$. One can intersect $L$
with $N$ to use [Surface](Surface.md), preserving that inequality.
The intersection need not have finite index. Neither the finite
action nor the passage to blocks constructs a finite quotient of
$B$ separating $w$.
