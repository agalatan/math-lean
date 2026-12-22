# Finite matrix images of based powers

codex-2127 · [Task 421](https://github.com/agalatan/math-lean/issues/421) · **P**, author only, outside Lean.

Use [Depth](Depth.md) and [Families](Families.md) with their inputs.
Write $D=C_5*C_5$, $N=D^5$, $M=\ker(D\to R(2,5))$ and
$Q_n=\langle v^5:\ell(v)\le n\rangle$, with reduced syllable length.
Use a free basis $X$ of $M$ of syllable lengths at most $l=2\delta+1$,
where $\delta$ bounds the syllable diameter of $R(2,5)$. A witness is
a transitive $M$-action of degree $m>1$ in which $Q_n$ fixes a point.

**Uniform exclusion.** Fix $d$. There is an $n(d)$ such that for any
map $\rho:M\to\mathrm{GL}_d(k)$ of finite image over **any** field,
$$
                     \rho(Q_{n(d)})=\rho(M).
$$
This works simultaneously for every action of that image. It also
holds with $\mathrm{PGL}_d$ as target. We give no numerical bound for
$n(d)$. The explicit span bound below alone does not give equality
of groups.

**Size and dimension together.** Fix $b,A>0$ and a positive integer $d$. For sufficiently
large $n$ and $m\le 2^{bn}$, every nontrivial primitive quotient of
a witness has a nonabelian simple composition factor $S$ satisfying
both
$$
       |S|> n^A,\qquad
       S\text{ has no faithful projective representation of degree }
       \le d\text{ over any field}.
$$
The order improvement uses the diameter bound of Breuillard and
Tointon. The dimension argument uses Larsen and Pink. Neither
conclusion decides whether witnesses exist at unbounded radii,
or whether $J_2$ survives.

## 1. A span identity

For a finite image $\rho:M\to\mathrm{GL}_t(k)$ we have
$$
 \operatorname{span}_k\rho(Q_n)=\operatorname{span}_k\rho(M)
 \qquad(n\ge\delta+l(t^{10}-1)).
$$
First, $\rho(N)=\rho(M)$. Otherwise $M/N$ has a nontrivial finite
quotient. The kernel of this quotient has finite index in $D/N$.
Its core gives a finite quotient of $D/N$ not killing $M/N$,
contrary to the defining property of the largest finite quotient.

Fix a representative $g$ of a coset of $M$ in $D$, of length at
most $\delta$. For $w\in M$ use the ordered identity
$$
 (gw)^5=g^5 (g^{-4}wg^4)(g^{-3}wg^3)(g^{-2}wg^2)(g^{-1}wg)w.
$$
[Twists.mjs](Twists.mjs) replays this identity in the free group. Run
`node research/burnside-factors/Twists.mjs` from the root.

The five variable matrices after applying $\rho$ are representations
in $w$. Their ordered tensor product has degree $t^5$. Its values on
$X^{\pm1}$-words of length at most $t^{10}-1$ span all its values,
since the increasing spans start in dimension one, are bounded by
$t^{10}$ and stabilize at the first equality by right multiplication.
Multiplying the five matrices in order and prepending $\rho(g^5)$
is a **linear** operation on the tensor product of matrix spaces.
Thus $\rho((gw)^5)$ lies in the span of $\rho(Q_n)$ for every $w$.
Vary $g$. This span is a unital algebra, so it contains $\rho(N)$,
as claimed.

In particular every subspace invariant under the short powers is
invariant under the whole image. Also, two representations of degree
$t$ agreeing on $Q_n$ agree everywhere if the bound is used with
$2t$. Apply the identity to the direct sum and use the linear
condition of equality of its blocks. Each representation here has
finite image. There is no bound required on the polynomial degree
of a field twist of a representation.

## 2. Finite images in simple algebraic groups

Work over algebraically closed fields, enlarging the field as needed.
Fix an integer $D_0\ge 1$. For each of the finitely many simple root
systems of dimension at most $D_0$ (dimension of the associated
group), let $G$ be the connected adjoint simple group. Use the
representation from [Larsen–Pink, Theorem 0.6](https://people.math.ethz.ch/~pinkri/ftp/LP5.pdf#page=3).
Call a finite subgroup general here if every subspace it preserves
in this representation is $G$-invariant. Also choose a faithful matrix
realization of $G$ of uniformly bounded degree, e.g. a split integral
realization on geometric fibers. Take $u_0$ to cover the span bound
of §1 for the first representation and for twice the dimension of
the faithful one, for all these root systems, and $3\delta+1$.

Let $\alpha:M\to G$ have finite general image $\Gamma$. Then
$L=\alpha(Q_{u_0})$ is general by §1. The cited theorem applied to
**$L$** gives a Frobenius map $F$ of $G$ with
$$
                         (G^F)'\le L\le G^F
$$
and $(G^F)'$ simple. In the faithful realization $\alpha$ and
$F\circ\alpha$ agree on $Q_{u_0}$, so §1 gives $\Gamma\le G^F$.
Hence $\Gamma'\le L$, and $L=\Gamma$ by the abelianization part
of Depth §1. If $\Gamma$ is nonsolvable, $(G^F)'$ is nonabelian
simple, hence perfect, so $\Gamma'=(G^F)'$. If $\Gamma$ is solvable,
it has derived length at most two.

For a nongeneral image, choose an invariant subspace not invariant
under $G$. Its stabilizer in $G$ is a proper algebraic subgroup of
strictly smaller dimension and at most $B_0=B_0(D_0)$ components.
Indeed these stabilizers form a constructible family over the finitely
many Grassmannians for the fixed representations over the integers.
Use [Larsen–Pink, Proposition 1.4](https://people.math.ethz.ch/~pinkri/ftp/LP5.pdf)
for the component bound, taking reduced subgroups on geometric
fibers. Increase $B_0$ to at least two.

## 3. A single substitution with bounded iteration count

Fix an order cap $T\ge B_0$ on finite images, a threshold
$B_0\le s\le T$ and any $\epsilon>0$. They are parameters for
constructing one endomorphism of $M$. The bounds on radius and
iteration count below will be independent of $T$.

Include all epimorphisms from $M$ to

1. nonsolvable general images in §2 of order at most $T$,
2. nonabelian simple groups of order at most $s$.

Use abstract targets up to isomorphism. The list is finite by
finite generation. For the second set, apply
[Breuillard–Tointon, Corollary 1.4](https://arxiv.org/pdf/1506.00886#page=3)
to the symmetric image of the basis with identity adjoined.
Every element lifts within $O_\epsilon(s^\epsilon)$ letters. The
fifth powers generate each such simple group by normality and
the impossibility of exponent five. Hence there exists
$u=O_{D_0,\epsilon}(s^\epsilon)$, at least $u_0$, such that $Q_u$
maps onto each target separately.

All targets have nonabelian simple derived groups. Use the joint
correction of [Families §3](Families.md#3-excluding-a-family-of-composition-factors)
at $r=u+2l$. In brief, retain one restriction per kernel on $M'$.
An identification on $Q_r'$ intertwines the letter conjugations
on the simple images of $Q_u'$, forcing identical kernels on $M'$.
Thus $Q_r'$ maps onto the whole retained product. After matching
$x\in X$ in abelianization one can correct in $Q_r'$ to obtain
$c_x\in Q_r$ agreeing with $x$ on every listed map. Set
$\phi(x)=c_x^{-1}x$. In particular $\phi(M)\le M'$.

Say a finite group costs at most $j$ if every map into it from $M$
kills $\phi^j(M)$. Use the rules of Depth §3 for this fixed $\phi$.
Costs pass to subgroups, combine by maximum for direct products
and add in extensions. Groups of order at most $s$ cost at most
the logarithm of their order (base two), since at every nontrivial
stage a simple quotient of the current image is killed. Solvable
groups cost at most their derived length.

**Dimension induction.** Every finite subgroup of order at most $T$
of a connected linear algebraic group of dimension at most $D_0$
costs $O_{D_0}(1)$. Moreover, each of its nonabelian simple sections
either has order at most $B_0$ or embeds in an adjoint simple group
of dimension at most $D_0$.

Here are the details. Use induction on dimension with trivial base
at zero. At each dimension first treat the adjoint simple case.
For the cost take an arbitrary map into the finite subgroup and
use its actual image. A general image costs at most two by §2 and
the first set of epimorphisms. Otherwise pass to the proper
stabilizer above. Pay at most $\log B_0$ for the component group
image and use induction inside the identity component.

For the assertion about sections, take any subgroup of the finite
subgroup admitting a nonabelian simple quotient. If general, its
simple derived group maps onto that quotient, giving the embedding.
Otherwise the intersection with the stabilizer's identity component
maps either trivially or onto. In the first case the quotient has
order at most $B_0$, and in the second use induction.

For a general connected linear algebraic group use the standard
structure theorem over an algebraically closed field. Modulo the
connected solvable radical the group is semisimple, and modulo the
finite center of that quotient it is a product of adjoint simple
groups of at most the original dimension. The solvable kernel costs
at most $D_0+1$, since successive closed derived subgroups of a
connected solvable group are connected and strictly decrease dimension
until trivial, and the extra central layer is abelian. Apply the
adjoint case to each finite projection. Nonabelian simple sections
come from the projections, by filtering a subgroup of a product
by successive coordinate kernels. This proves both assertions.
In particular the simple sections themselves cost $O_{D_0}(1)$
by the cost assertion just proved and the small-order case.

Now take $D_0=d^2$ for an integer $d\ge1$, and $s=B_0$. Apply
[Depth §2](Depth.md#2-iterating-at-linear-cost), which for $j\ge1$
gives
$$
 x\phi^j(x)^{-1}\in Q_{r+2(\lfloor 5r/2\rfloor+\delta+1)(j-1)}
 \quad (x\in X).
$$
Take $T$ large enough to include the image under consideration.
The dimension induction kills $\phi^j(M)$ in that image at bounded
$j$, both for $\mathrm{GL}_d$ and for $\mathrm{PGL}_d$. So the
displayed subgroup maps onto the image. Only the substitution needs
to depend on the cap. This proves uniform exclusion.

## 4. Large factors of high degree

Let $H$ be the image on a nontrivial primitive quotient. Set
$T=\max(B_0,|H|)$ and take $s$ to be the maximum of $B_0$ and
the orders of the nonabelian composition factors of $H$ with no
faithful projective representation of degree at most $d$. Use §3
with these parameters. Every nonabelian simple section of $H$ has
order at most $s$ or costs $O_d(1)$ by the dimension induction.
Indeed it is a section of a composition factor, by intersecting
a composition series with the subgroup and projecting. For a factor
with such a representation apply the induction to that factor
inside the appropriate projective linear group. This step avoids
assuming that the representation of a group descends to its quotients.

It follows that the automorphism group of every such simple section
costs $O_d(1+\log s)$. The inner group costs this much, and the outer
group has derived length at most three by the classification-dependent
bound in [Nikolov–Segal, Proposition 1.18](https://arxiv.org/pdf/1102.3037#page=9).

In the permutation induction of Depth §3 use this automorphism cost
instead of $(1+\log s)^2$. More explicitly, on a primitive section of
degree $h$ the radical and socle argument there pays
$O_d(1+\log s)+2+7\log\log h$ plus a permutation section on at most
$4(\log h)^2$ points. For bounded degrees one can pay bounded cost
by a composition series, using the simple section bounds (or
$O_d(1+\log s)$). Thus the same induction on orbits and blocks
gives cost $O_d((1+\log s)\log h)$ for permutation sections and
$O_d((1+\log s)(1+\log\log h))$ in the primitive case. There is no
need for cost to pass to arbitrary quotients.

If the radius in §3 for this primitive cost were at most $n$, the
whole primitive image would fix the distinguished block. Therefore
$$
         n=O_{d,\epsilon}\big(s^\epsilon(1+\log s)
                                    (1+\log\log m)\big).
$$
Suppose $s\le n^A$. Taking $\epsilon=1/(2A)$ and $m\le2^{bn}$
gives $n=O_{d,A,b}(\sqrt n(1+\log n)^2)$, impossible for large $n$.
Thus the **same** composition factor exceeds both thresholds.

The alternating completions of Families are consistent with this
conclusion. The argument does not bound the necessary dimension as
a function of radius explicitly. In particular it leaves open the
construction of a partial action keeping the F path open.
