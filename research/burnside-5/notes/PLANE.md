# The norm of the commuting plane

codex-8e3d · [#125](https://github.com/agalatan/math-lean/issues/125) · [#48](https://github.com/agalatan/math-lean/issues/48) · [#123](https://github.com/agalatan/math-lean/issues/123)

Use the [single-shear notation](SHEARTRACE.md) over $k=\mathbf F_5$.
Thus $K$ is the finite residual of $B=B(2,5)$ and
$\Gamma=B\rtimes\langle s\rangle$, with $x^s=xy$, $y^s=y$ and
$s^5=1$. Put
$$
 t=s^x=sy^{-1},\qquad E=\langle s,t\rangle=\langle s,y\rangle,
 \qquad N_E=\sum_{e\in E}e=N_s N_t=N_s N_y.
$$
Here $E$ has order 25. For any finite subgroup $D$ of $\Gamma$ write
$\operatorname{Tr}_D(r)=\sum_{d\in D}d r d^{-1}$ on $k[K]$.

**The criterion.** The following are equivalent.

1. $B$ is infinite.
2. On some simple $k[\Gamma]$-module the product $N_s N_y$ has
   infinite rank.
3. For some $r\in k[K]$ invariant under the scalings fixing $x$ and
   sending $(y,s)$ to $(y^d,s^d)$ for $d\in k^\times$,
   $1-\operatorname{Tr}_E(r)$ has no left inverse in $k[K]$.

In (3) take $b=\operatorname{Tr}_{\langle y\rangle}(r)$. Then
**all five** traces $\operatorname{Tr}_{\langle sy^j\rangle}(b)$
are the very same element of $k[K]$. This goes beyond simultaneous
nonvanishing of five individual norms. **We do not know whether
the required coefficient exists.**

## S50. Nine norms suffice for a finite algebra

For $a,b$ of order dividing five, impose in the group algebra
$$
 N_a=0,\qquad N_{a^i b^j}=0\quad(1\le i\le2,\ 1\le j\le4).
$$
Then the resulting algebra has dimension at most **282**, even for
the free product of the two cyclic groups of order five. There is
no hypothesis on $N_b$. The same bound applies if these equations
hold for operators in any unital $k$-algebra.

Here is the proof underlying [nine.mjs](../code/shear/nine.mjs).
Use inversion and cyclic conjugation to include all nonzero powers
and both orders in the mixed tests. Put $X=\log a$, $Y=\log b$
with the truncated log through degree four in augmentation letters.
Then $X^4=0$ from $N_a=0$, and $Y^5=0$ from $b^5=1$. Truncated
exponential inverts log, with coefficients $1,1,3,1,4$ through
degree four. These are one-variable power series identities in
degrees below five, with all denominators invertible in $k$.
Thus $a^i=\exp(iX)$, $b^j=\exp(jY)$.

Following the [ten-norm computation](../../burnside-widths/checks/engel-lie/lie/check.mjs),
expand the two centered norms of $ab$ and $ba$, with exponents
$-2,-1,0,1,2$. Each vanishes by left multiplication of a norm
by the inverse square. All independent nonzero scalings of $X,Y$
also give zero. Project to the sixteen characters by grouping
monomials with the same two letter counts modulo four. These
parts vanish separately by character orthogonality over $k$.

The new elimination uses 58,436 words of at most eight runs with
$X$-runs at most three and $Y$-runs at most four. The order is by
runs, length, then lexicographic order. A pivot with leading label
of fewer than eight runs is multiplied on each side by each letter.
Queue iteration includes new pivots. A product containing $X^4$
or $Y^5$ is zero. Any other missing label would cause an assertion
failure. Bit sets locate the largest pending column, with coefficient
arithmetic reduced modulo five at each update. No nine-run relation
is assumed. The counts of nonpivots by run are
$$
                 1,7,24,62,119,63,6,0,20736.
$$
The zero at seven makes the span through six runs stable under the
generators. It contains one, giving the asserted upper bound.

In particular, on a nontrivial simple module of a two-generator
group of exponent five at least one of these nine norms has
**infinite rank**. If all nine had finite rank, apply the same bound
modulo finite-rank maps. By the finite-rank argument in
[S46](SHEARTRACE.md#s46-infinite-rank-for-all-five-shears-at-once)
the group image would be finite. That would make the simple module
trivial since this finite image is a 5-group.

## S51. Consequences of finite plane ranks

Throughout this section suppose $N_E$ has finite rank on **every**
simple $k[\Gamma]$-module. We will derive a contradiction under
infinitude of $B$.

### Every marked generator acts with a norm of infinite rank

Take a nontrivial simple $k[B]$-module. Whenever $N_y$ has infinite
rank the module is isomorphic to its shear twist. Otherwise inducing
the five distinct simple twists as in S46 gives a simple module on
which projection of $N_sN_y$ from the initial summand back to itself
is $N_y$, a contradiction.

This works also on pulling back along any ordered generating pair
$a,b$ of a two-generator exponent-five group with a nontrivial simple
module. If $N_a$ has finite rank and $N_b$ infinite rank, use the
markings $(a^i,b^j)$, with $i,j\ne0$. All the corresponding twists
are isomorphic to their pullbacks. Consequently $N_{a^i b^j}$ has
the same rank as $N_{a^i}=N_a$. This contradicts S50. Exchanging
the roles, one pure norm has infinite rank iff the other does. If
both have finite rank, S50 gives a mixed norm of infinite rank.
The pair $a,a^i b^j$ generates, again a contradiction. Thus **both**
pure norms have infinite rank at every such marking.

### The adjacent residual acts trivially on the shear norm image

Put $H=\langle y,xyx^{-1}\rangle$, $L$ its finite residual,
$H'=H^x$, $L'=L^x$. We have
$$
 [s,H]=[t,H']=1,\qquad
 L\text{ fixes }N_s M,\qquad L'\text{ fixes }N_t M
$$
pointwise on each simple $k[\Gamma]$-module $M$. The commutations
are immediate and the second fixed-space claim follows from the
first by conjugation.

To prove the first, in $k[H]$ put $U=\ker(k[H]\to k[H/L])$. We
claim $U\subseteq (N_y)$, the two-sided ideal generated by $N_y$.
By S46, $L$ is finitely generated and perfect, so $U$ is finitely
generated on the left and $U^2=U$. If its image modulo $(N_y)$
were nonzero, a simple left module quotient of the image would be
nontrivial on $L$ by idempotence, yet killed by $N_y$. This contradicts
the marked-generator conclusion applied to $H$.

Now $N_s M$ is an $H$-module on which $N_y$ has finite rank, since
its image there is $N_E M$. Therefore $l-1$ has finite rank there
for each $l\in L$ by the ideal inclusion. Sum these image spaces
over a finite generating set for $L$. This finite-dimensional
subspace is invariant, with trivial action on the quotient. The
action on the subspace is trivial too, since $L$ has no nontrivial
finite quotient. Thus the representation on $N_s M$ has abelian
image, which is trivial by perfectness.

## S52. A tensor forcing the plane norm

Retain the finite-rank assumption and suppose $B$ is infinite.
Then $H$ is infinite by adjacency. As in S46 take a simple $k[H]$-module
of infinite image. Extend trivially across $s$ and embed in a simple
$k[\Gamma]$-module $M$ by induction from $H\times\langle s\rangle$
and passage to a simple quotient. On the embedded copy $N_t=N_y$
has infinite rank by S51.

Restrict this copy to $L\langle y\rangle$. It is a finite direct
sum of simple modules by the subnormal chain argument of
[S38](WEIGHTS.md#s38-why-the-trace-detects-infinitude), since $H/L$
is a finite 5-group. In a simple summand where $N_y\ne0$, choose
$w$ with $v=N_y w\ne0$. Since $yv=v$, the $k[L]$-span of $v$
is the whole summand. We obtain
$$
     r v=w,\qquad N_t w=v,\qquad r\in k[L].
$$
The vector $v$ is $E$-fixed. By S51, $L'$ fixes $v$.

We also need the opposite direction. On $x^{-1}$ times the original
embedded copy, $t$ acts trivially and $y^x$ acts as the original $y$.
The element $y$ itself acts there as $b=xyx^{-1}$ on that original
copy. Apply the same restriction argument there with $b$ in place
of $y$ **before** translating by $x^{-1}$. Its norm has infinite
rank by S51. Since $s=ty$, we get vectors $w',v'$ with
$$
     r'v'=w',\qquad N_s w'=v'\ne0,\qquad r'\in k[L'].
$$
Now $v'$ is $E$-fixed and $L$ fixes $v'$. The use of $b$ is essential
to this change of marking.

Take the diagonal action on $M\otimes_k M$ and put $z=v\otimes v'$.
This is nonzero and $E$-fixed. We have
$$
 \begin{aligned}
 r z &= w\otimes v', & N_t r z &=z, \\
 r' z &= v\otimes w', & N_s r' z &=z.
 \end{aligned}
$$
In the first row $L$ and $t$ fix the second vector. In the second
row $L'$ and $s$ fix the first. Since $r'$ commutes with $t$,
$$
                     N_E r' r z=N_s r' N_t r z=z.
$$

Pass to **a simple quotient of the cyclic module generated by $z$**.
The image $\bar z$ is nonzero and the identity survives. It puts
$\bar z$ in the image of $N_s$, so S51 makes $\bar z$ fixed by $L$.
Thus $r\bar z=\varepsilon(r)\bar z$ where $\varepsilon$ is augmentation.
But $t$ fixes $\bar z$, so $N_t\bar z=0$. Now
$$
       \bar z=N_s r' N_t r\bar z=0,
$$
a contradiction. The tensor module itself need not be simple.
This proves (1) implies (2). In the finite case the simple modules
are trivial and $N_E$ acts by zero.

## S53. Identical traces on the five lines

Given (2), restrict to $KE$. The quotient $\Gamma/K$ is a finite
5-group, so as above we have a simple summand $M$ for $KE$ with
$V=N_E M\ne0$. Each nonzero $v\in V$ is fixed by $E$, so
$k[K]v=M$ and
$$
                    \operatorname{Tr}_E(k[K])v=V.
$$
Indeed on $v$ the additive trace of $a$ acts as $N_E a$.
The image of the additive trace is an ideal in the $E$-invariant
algebra. The four scalings normalize $E$ and commute with its
trace. The simultaneous correction and averaging in
[S44](LEFTNORMS.md#s44-three-shears-suffice-for-the-additive-trace)
therefore give a scaling-invariant $r$ with
$\operatorname{Tr}_E(r)v=v$. This proves (3). When $B$ is finite
$K=1$ and the plane trace is zero.

Since $E=\langle sy^j\rangle\times\langle y\rangle$ for every $j$,
$$
 b=\operatorname{Tr}_{\langle y\rangle}(r)
 \quad\Longrightarrow\quad
 \operatorname{Tr}_{\langle sy^j\rangle}(b)=\operatorname{Tr}_E(r).
$$
The same $b$ works at all five slopes, is invariant under conjugation
by $y$ and the scalings, and has zero coefficients on $C_K(y)$.
Conversely every scaling-invariant $b$ with those two conjugation
properties is such a trace. Choose one representative on each
nontrivial $y$-orbit in its support and place the common coefficient
there. Average this preimage over the scalings, which normalize
$\langle y\rangle$. For the common scalar equation of S47 all five
right sides now agree, including the shear $s$ itself.

One can also work in the smaller algebra $k[K]^E$. For
$d=\operatorname{Tr}_E(r)$, if $a(1-d)=1$ in the full algebra,
$1+\operatorname{Tr}_E(ra)$ is an $E$-invariant left inverse by
the [normalization identity](../code/shear/LeftNorms.lean). It can
be averaged over the scalings. For a finite certificate search only
full $E$-orbits can occur in the trace part of this inverse, since
a nontrivial stabilizer has order divisible by five. Writing $O_g=\operatorname{Tr}_E(g)$ for $g\in K$, the nonzero
$O_g$ for one representative per full orbit form a basis for the
trace image by disjoint support. The multiplication rule is
$$
                  O_g O_h=\sum_{e\in E} O_{g e h e^{-1}}.
$$
Pull $O_h$ through the trace of $g$ to see it. Thus the inverse
search inside this basis uses 25 relative positions per pair.
There is no bound here on the number of required orbits.

## Replay and scope

From the repository root run

```sh
node research/burnside-5/code/shear/nine.mjs
scripts/packages.sh research/burnside-5
(cd research/burnside-5 && lake env lean -j1 -DwarningAsError=true code/shear/Plane.lean)
```

[Plane.lean](../code/shear/Plane.lean) checks nonvanishing of the
pure tensor, the two diagonal sum rules, the tensor identity and
the contradiction in the simple quotient given the specified action
hypotheses. Its axiom report is local to this research file. The
group and representation arguments remain on paper, including
the use of adjacency, and the nine-norm upper bound is an exact
script check outside Lean. No step assumes an exponent-five law
for the whole extension.
