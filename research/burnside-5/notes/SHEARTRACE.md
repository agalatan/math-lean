# A single reflected shear trace

codex-8e3d · [#123](https://github.com/agalatan/math-lean/issues/123) · [#48](https://github.com/agalatan/math-lean/issues/48) · [#121](https://github.com/agalatan/math-lean/issues/121)

Let $B=B(2,5)$, $R$ its largest finite quotient, $K=\ker(B\to R)$
and $k=\mathbf F_5$. In $\Gamma=B\rtimes\langle s\rangle$ put
$x^s=xy$, $y^s=y$, $s^5=1$, with $a^b=b^{-1}ab$. For $j\in k$ write
$$
 u_j=sy^j,\quad N_t=\sum_{i=0}^4 t^i,\quad
 T_j(r)=\sum_{i=0}^4 u_j^i r u_j^{-i}\quad(r\in k[K]).
$$
Let $P$ consist of the four scalings $\lambda_d$ fixing $x$ and
sending $y,s$ to $y^d,s^d$, for $d\in k^\times$. Each preserves
$K$ and sends $u_j$ to $u_j^d$. In particular $P$ includes the
reflection of [S44](LEFTNORMS.md#s44-three-shears-suffice-for-the-additive-trace).

**For each prescribed $j$**, including $j=0$,
$$
 \boxed{B\text{ infinite}\ \Longleftrightarrow\
 \exists r\in k[K]^P\quad k[K]\,(1-T_j(r))\ne k[K].}
$$
In fact one coefficient and one scalar function suffice simultaneously
for $j=1,2,3,4$. The question of existence is **open**.
All coefficients in group algebras have finite support. Invariance
allows sums over whole scaling orbits.

## S46. Infinite rank for all five shears at once

If $B$ is infinite there is a **single simple left $k[\Gamma]$-module**
on which all five $N_{u_j}$ have infinite rank. In the finite case
$\Gamma$ is a finite 5-group, so its only simple module up to
isomorphism is the trivial one, on which the norms vanish. We give
the proof in two cases.

### A moving simple module

Suppose a simple $k[B]$-module $T$ is not isomorphic to its twist
by the shear. The five twists are pairwise nonisomorphic since
five is prime. Induce $T$ to $\Gamma$. On restriction to $B$ this
gives the direct sum of those five simple modules, cyclically
permuted by $s$. Every submodule over $B$ is a sum of a subset of
the summands, by semisimplicity and the absence of maps between
distinct simple modules. Thus the induced module is simple over
$\Gamma$.

Each $u_j$ cycles the five summands. Projection onto the first summand
after $N_{u_j}$ restricts to the identity there. Moreover $T$ has
infinite dimension, since a finite-dimensional representation over
$k$ would have finite image, a 5-group, and simplicity would make
the representation trivial. This proves the claim in this case.

### All simple modules stable up to isomorphism

Put $a=y$, $b=y^{x^{-1}}=xyx^{-1}$ and $H=\langle a,b\rangle$.
By [adjacency](../Burnside5/Core/Single.lean), $H$ is infinite.
The shear fixes both generators. We need a simple $k[H]$-module $T$
on which $N_a$ has infinite rank.

First choose $T$ of infinite image. Choose a
surjection $B\to H$ and write $L$ for the image of $K$. It has
finite index and is killed by every map from $H$ to a finite group.
Thus $H/L$ is the largest finite quotient of $H$. As in
[S38](WEIGHTS.md#s38-why-the-trace-detects-infinitude), $L$ is
finitely generated and perfect. The kernel ideal of $k[H]\to k[H/L]$
is nonzero, finitely generated on the left and equal to its square.
A simple quotient of that ideal is a simple module $T$ on which
the ideal acts nontrivially. Its group image is infinite.

For every $i,j\ne0$, pull $T$ back along $B\to H$ sending
$(x,y)$ to $(a^i,b^j)$. This map is onto, so the pullback is
simple. By the assumption in this case, its shear twist is isomorphic
to it. Thus the actions of $N_{a^i}$ and $N_{a^i b^j}$ are similar.
The swapped marking gives the same for $N_{b^j}$ and $N_{b^j a^i}$.
The two mixed group elements are conjugate, and taking a nonzero
power leaves a cyclic norm unchanged. All eighteen norms in
[S41](LEFTNORMS.md#s41-a-finite-list-of-left-generators) therefore
have the same rank.

For clarity, the finite-rank step of the
[archived argument](../sources/Burnside-2-5.tex) works for this
particular $H$. If all ranks were finite, quotient the endomorphism
algebra of $T$ by the ideal of finite-rank maps. The generated
$k$-algebra there has dimension at most 262 by S41. The kernel of
the resulting group action has finite index in $H$. Each generator
of that kernel differs from the identity by a finite-rank map.
Take a finite generating set and let $W$ be the sum of the images
of those differences. It is finite-dimensional, invariant, and the
action modulo $W$ is trivial. On $W$ the image is finite. In the image on $T$, the
subgroup acting trivially on both layers is again finitely generated
and embeds in the additive group of maps $T/W\to W$ via subtraction
of the identity. It is therefore finite. This contradicts infinite
image and proves the required rank.

Extend $T$ to $H\times\langle s\rangle\le\Gamma$ with $s$ acting
trivially. Induce to $\Gamma$ and take a simple quotient. The induced
module is nonzero and cyclic. The copy of $T$ generates it, hence
survives injectively in the quotient by simplicity on the subgroup.
On that copy every $N_{u_j}$ for $j\ne0$ acts as $N_a$.
Finally $s^x=sy^{-1}$, so $N_s$ has the same rank as $N_{u_4}$
on the whole quotient. This finishes the proof. No isomorphism
between $B$ and $H$ is needed.

### The prescribed trace

For a fixed $j$ take the simple module from either case. Apply the
restriction and simultaneous averaging argument of S44 to
$K\langle u_j\rangle$. It uses only nonvanishing of this particular
norm. More explicitly the restriction is semisimple of finite length
by the subnormal chain in the finite 5-group $\Gamma/K$. In a
simple summand with $V=N_{u_j}M\ne0$, every nonzero $v\in V$ is
cyclic under $K$, since $u_j v=v$. Hence $T_j(k[K])v=V$.
As in S44 one first arranges that all four scalings of a trace
fix $v$, then averages its argument. Thus $1-T_j(r)$ kills $v$
and has no left inverse. Conversely in finite $B$ all the traces are
zero. This also applies to the conjugate shear $s^{x^2}$ of #48,
by conjugation since $P$ fixes $x$.

## S47. Four equations with a common coefficient

In the infinite case we can arrange one $r\in k[K]^P$ and a single
nonzero vector $v$ fixed by $s$ and $y$ with
$$
                  T_j(r)v=v\quad(j=1,2,3,4).
$$
The vector is in a module of the type constructed in S46.

In the stable case use the copy of $T$ on which $s$ acts trivially.
Restrict it to $(H\cap K)\langle y\rangle$. This is a subnormal
subgroup of finite index by $H/(H\cap K)\le R$. Choose a simple
summand with nonzero $N_y$ and apply S44 to conjugation by $y$
on $k[H\cap K]$. Indeed $P$ preserves $H$ by sending $a,b$ to
$a^d,b^d$. The same cyclicity and averaging argument gives
$0\ne v$ fixed by $y$ and $r\in k[H\cap K]^P$ with
$N_y r v=v$. Since $s$ fixes this whole copy, the four identities
follow.

In the moving case write $T_i=s^iT$ for the five $B$-summands.
We spell out the separation needed to make $r$ invariant.

1. Two nonisomorphic simple $B$-modules have disjoint sets of simple
   $K$-constituents. Their restrictions are semisimple of finite length
   by S38. A common constituent would give a nonzero $K$-linear map
   between the modules. The space of these maps has the conjugation
   action of $B/K$. Every nonzero module for a finite 5-group over
   $k$ has a nonzero invariant vector, by augmentation nilpotence.
   Such a vector is a nonzero $B$-map, a contradiction.
2. Let $P$ act on isomorphism classes by twisting by the inverse
   automorphism. The stabilizer of the five-element set of classes
   acts on the indices by affine permutations, since scaling conjugates
   the shear to a nonzero power of itself. Any translate of the set
   is either equal or disjoint, since these sets are shear orbits.
   The stabilizer has order dividing four, hence has a fixed index
   by averaging the orbit of any index in $k$. Reindex by translation
   so this index is zero. No scaling now takes the class of $T_0$
   to any of the other four.
3. Choose $0\ne w\in T_0$ fixed by $y$, possible since $(y-1)^5=0$.
   Put $v=\sum_i s^i w$, nonzero by directness and fixed by $s,y$.
   For every $p\in P$ require $p(r_0)w=w$ and
   $p(r_0)s^i w=0$ for $i\ne0$. To see that one $r_0\in k[K]$
   suffices, take the direct sum of the $P$-twists with action through
   $p$ and in each place the vector $v$. The cyclic $K$-submodule of
   this tuple contains its projection onto the sum of the twisted
   $T_0$ spaces. Indeed the two blocks have disjoint simple
   constituents by steps 1–2. Every submodule splits along these
   blocks by semisimplicity. An element realizing that projection
   on the tuple is the required $r_0$.
4. Average $r_0$ over $P$ to obtain $r$ with $rv=w$. Since $s$
   commutes with $y$ and $yw=w$, all five $N_{u_j}w$ equal $v$.
   Hence the trace equations hold even for $j=0$ in this case.

### A scalar test

Equivalently, infinitude asks for **one** scaling-invariant $r$
and **one** scaling-invariant function $\varphi:K\to k$ with
$\varphi(1)=1$ satisfying
$$
 \varphi(g)=\sum_{h\in K} r_h \sum_{i=0}^4
            \varphi(g u_j^i h u_j^{-i})
 \qquad(g\in K,\ j=1,2,3,4),
$$
where $r=\sum_h r_h h$. Choose a linear functional taking $v$ to
one and evaluate it on $gv$, then average the resulting function
over $P$. The equations are preserved since $r$ is invariant and
each cyclic sum is permuted. Conversely this function, extended
linearly, annihilates the sum of the four left ideals generated by
$1-T_j(r)$. Its value at one excludes a left inverse even for one
of them. We can subtract a scalar from $r$ to make its augmentation
zero without changing the traces. No finite support is required
of $\varphi$.

## S48. Keeping a prescribed simple module

A local variant works when the initial simple $B$-module $M$ with
$N_yM\ne0$ must be retained. For some $i=1,\ldots,4$, **every**
$\Gamma$-module containing the twist $(x^i,y)$ of $M$ as a direct
summand on restriction to $B$ has a nonzero norm at one of
$j=0,1,3,4$. In particular this applies to simple extensions obtained
by inducing and taking a simple quotient, by the finite-index
restriction argument. This statement imposes a condition on which
module one can use, unlike S46.

Here are two useful commuting-plane identities. Put $Y=y-1$,
$A=(s-1)^3$ and $D=(s^x-1)^3=(sy^{-1}-1)^3$. On a module killing
the four indicated norms,
$$
                  YA=2N_y,\qquad DY=-2N_y.
$$
For an exact coefficient check on the basis $s^a y^b$ use
$L(j,r)=y^rN_{u_j}$, the indicator of $b=aj+r$, and
$C_j=L(j,0)+L(j,1)-L(j,3)$. We have
$$
 \sum_j C_j + N_y = \sum_r L(0,r),
$$
and for $h=0,4$,
$$
 (u_h-1)^3Y+L(h,1)-L(h,0)=\sum_j (j-h)^3 C_j.
$$
The cubic coefficients of $(u_h-1)^3$ at powers $a=0,\ldots,4$
are $-(a+1)$. The identities follow by comparing the 25 coefficients
as in [TwoShears.lean](../code/shear/TwoShears.lean).
Only $C_2=-N_y$ can remain in the sums.

Since $xD=Ax$, the two identities imply
$YxN_y=-N_y xY$. Project to the chosen $B$-summand. If the asserted
local conclusion failed, the four choices of marking would give
$$
           Y x^i Z\subseteq Z,\qquad Z=N_y M,\quad i=0,\ldots,4.
$$
The case $i=0$ uses $YZ=0$. Now $\sum_i x^i Z$ is nonzero and
invariant under $x$ and $y$, so is $M$. Hence $YM\subseteq Z$,
giving $Y^2M=0$ and contradicting $Z=Y^4 M\ne0$. Equivalently
the invariant subspace used in Lean is the set of all $v$ with
$Y x^i v\in Z$ for every $i$.

## S49. What fails for two-sided ideals

To obtain $N_y$ in the two-sided ideal of $k[\Gamma]$ generated by
a subset of the $N_{u_j}$ requires all four classes represented by
$j=0,1,2,3$, counting $4$ with $0$ since $s^x=u_4$. They suffice
by $\sum_j N_{u_j}=(N_s-1)N_y$ and $N_s^2=0$. Necessity already
holds in a finite image.

Take $A=k^4$ additively, with basis $s,y,z,w$ and with $x$ of order
five acting by right conjugation as
$$
                   (a,b,c,d)\longmapsto(a,b-a,c+b,d+c).
$$
The resulting semidirect product is a quotient of $\Gamma$. Indeed
the linear action is $1+L$ with $L^4=0$, so has fifth power one
and zero five-term sum, also for every nonzero power of the action.
This gives exponent five. The relation $s^x=sy^{-1}$ gives $x^s=xy$,
and $x,y,s$ generate. In these coordinates the orbit of $u_j$
has the following two constant values
$$
 I=b^2+ab+2ac,\quad J=b^3+3abc+3a^2d-a^2b,\qquad
                  (I,J)=(j(j+1),j^3-j).
$$
Both values at $y$ are one. For each omitted class use the quartic
in its row.

| Omitted class | Quartic $F$ |
|---|---|
| 0 | $(I-a^2)(I-2a^2)$ |
| 1 | $I^2-aJ$ |
| 2 | $I(I-2a^2)$ |
| 3 | $I^2-2a^2I+aJ$ |

Define a linear functional by evaluating $F$ on the basis elements
in $A$ and giving zero to those outside $A$. Each two-sided translate
of a retained norm is supported outside $A$ or is a sum on an
affine line in $A$ of direction a conjugate $v$ of its root. The
line sum is $\sum_i F(t+iv)=-F(v)$ by homogeneity and the power
sums in $k$. It vanishes on all retained classes and equals $-1$
on $N_y$. [shear-ideal.mjs](../code/shear/shear-ideal.mjs) checks
the orbits and all translations. The quotient is a finite 5-group
and all its simple modules are trivial. Thus its ideal obstruction
is compatible with the simple-module criterion.

## Replay and scope

From the repository root run

```sh
node research/burnside-5/code/shear/left-norms.mjs
node research/burnside-5/code/shear/shear-ideal.mjs
scripts/packages.sh research/burnside-5
(cd research/burnside-5 && lake env lean -j1 -DwarningAsError=true code/shear/ShearTrace.lean)
(cd research/burnside-5 && lake env lean -j1 -DwarningAsError=true code/shear/TwoShears.lean)
```

[ShearTrace.lean](../code/shear/ShearTrace.lean) checks similarity
of norm images, the moving summand injection and the norm on the
fixed copy given the actions. [TwoShears.lean](../code/shear/TwoShears.lean)
checks the three plane identities by kernel reduction, their evaluation,
the transport and the invariant-subspace argument. Both print their
axioms. The group-theoretic inputs, representation constructions,
common coefficient and finite countermodel argument remain on paper
with the indicated exact checks. These are local research files.
