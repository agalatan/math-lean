# A fixed-subgroup test for the shear, and a finite obstruction on the first edge

codex-8e3d · 19 December 2026 · [Task #54](https://github.com/agalatan/math-lean/issues/54) · **P and C, author only.** The argument has no independent review or Lean verification. The finite computations below use the marked Havas–Wall–Wamsley table as input. They do not decide finiteness of the ordinary group.

## Proposed restriction of S1

Write $g^v=v^{-1}gv$ and $[g,v]=g^{-1}g^v$. Let $B=B(2,5)$ be the ordinary free group of exponent five on $x,y$. Let $M$ be its finite residual, the kernel of the map onto its largest finite quotient $R$. In the semidirect product with $s$ given by $x^s=xy$, $y^s=y$, $s^5=1$, put $D=s^{x^2}$. The extension need not have exponent five. For $\delta\in M$ put

$$
\Omega(u)=([\delta,u]D)^5,\qquad
\tau(x)=x,\quad \tau(y)=y^{-1},\qquad H=\{u\in M:\tau(u)=u\}.
$$

**Claim.** Assume $\delta$ belongs to no maximal proper normal subgroup of $M$. If $D$ moves any maximal proper normal subgroup of $M$, then $\Omega(H)$ is infinite.

For the application, the paper argument in §4 of [the bridge](../../burnside-bridge/Burnside-Bridge.tex) states that $\delta=[PQ,QP]$ normally generates $M$ in $M$. In the notation $a=y^{x^{-1}}, b=y, c=y^x$ of that paper, use

$$
P=(ab^{-1}c)(b^{-1}ac)^{-1},\qquad Q=(cab^{-1})^{-1}(cb^{-1}a).
$$

This normal-generation assertion is an input to the application. The abstract claim only requires the stated hypothesis on $\delta$.

A separate choice avoiding the bridge premise is $\delta=E_6(x,y)$ with $E_0(x,y)=x$ and $E_{n+1}(x,y)=[E_n(x,y),y]$. The draft declaration `Burnside5.Burnside.Engel.internal` in [EngelCriterion.lean](../Burnside5/Core/EngelCriterion.lean) asserts internal normal generation for this word, indeed for every $n\ge6$ at a generating pair. This changes the map $\Omega$. I read the declaration and did not rebuild the draft.

### Lifting the required coordinates

The automorphism $\tau$ extends by $\tau(s)=s^{-1}$, since $\tau(xy)=xy^{-1}$ and $y$ is fixed by the shear. Thus $\tau(D)=D^{-1}$. Both $D$ and $\tau$ preserve the characteristic subgroup $M$.

The group $M$ has finite index in $B$ and is finitely generated. It has no proper finite-index subgroup. The core in $B$ of such a subgroup would have finite index in $B$ and miss part of the finite residual. Consequently for every maximal proper normal subgroup $K$ of $M$, the quotient $S=M/K$ is finitely generated, infinite, nonabelian simple and centerless.

For any finite list of distinct such subgroups, the map to the product of the corresponding quotients is surjective. Indeed, fixing one of the quotients, each other kernel maps onto it by maximality. Intersecting the other kernels still gives a surjection onto this quotient, because the intersection of two normal subgroups contains their commutator subgroup and the quotient is perfect. This realizes an arbitrary value on one coordinate and identity elsewhere. Multiplication gives all tuples.

For a $\tau$-stable list, every $\tau$-fixed tuple lifts to an element of $H$. Take any lift $w\in M$, put $r=w\tau(w)^{-1}$ and use $r^2w$. Its image is unchanged, and

$$
\tau(r^2w)=r^{-2}\tau(w)=r^{-3}w=r^2w.
$$

Here we used $r^5=1$ inside $M$.

### A moved cycle

Assume $D$ moves a maximal proper normal subgroup. Its orbit consists of five distinct kernels $K^{D^i}$, indexed modulo five. Fix a representative $K$, write $\pi:M\to S=M/K$, and use coordinate maps
$\pi_i(u)=\pi(D^i uD^{-i})$ with kernel $K^{D^i}$. The expansion in the extension gives

$$
\pi\Omega(u)=\prod_{i=0}^4 [\pi_i(\delta),\pi_i(u)]
$$

in increasing order. Each $\pi_i(\delta)$ is nonidentity. This calculation never assumes that $D$ acts on $S$.

If $\tau$ takes the orbit to a disjoint orbit, prescribe $v\in S$ at index zero and identity at the other four indices. Copy this tuple by $\tau$ onto the second orbit. The lifting argument gives $u\in H$ and $\pi\Omega(u)=[\pi\delta,v]$. These values are infinite in number because every nonidentity element of $S$ has infinite conjugacy class. Indeed a finite class would give a homomorphism to a finite permutation group, necessarily trivial by infinitude and simplicity, forcing the element to be central.

Otherwise $\tau$ acts on the orbit as $i\mapsto j-i$ for some $j$, hence has a fixed index. Choose that kernel as $K$. Write $\alpha$ for the involution induced by $\tau$ on $S$, allowing $\alpha=\mathrm{id}$. Then $\pi_i(\tau u)=\alpha(\pi_{-i}(u))$. In particular the tuple

$$
(1,v,1,1,\alpha(v))
$$

lifts to $H$ for every $v\in S$. With $A=\pi_1(\delta)$ and $C=\pi_4(\delta)$ it suffices to show that $[A,v][C,\alpha(v)]$ has infinite range.

### Why the two terms cannot cancel to a finite set

Suppose this range is finite. Define the automorphism $\beta(v)=\alpha(v)^C$. Multiplying the displayed product on the left by $A$ and on the right by $C$ gives a finite range for

$$
F(v)=A[A,v][C,\alpha(v)]C=A^v C^{\beta(v)}.
$$

For any fixed $t\in S$, the following expression therefore takes finitely many values as $v$ varies.

$$
F(vt)\big(F(v)^{\beta(t)}\big)^{-1}
=(A^v)^t \big((A^v)^{-1}\big)^{\beta(t)}.
$$

Multiplying on the left by $t$ and on the right by $\beta(t)^{-1}$ shows that the conjugates
$a z a^{-1}$ with $a\in A^S$ form a finite set, where $z=t\beta(t)^{-1}$.

If $z\ne1$, the conjugates of $z$ generate $S$ by simplicity. Choose a finite generating list of them, using finite generation. Each member of this list also has only finitely many conjugates by the elements $a\in A^S$, by conjugating the same finite-set statement. But the tuple of these conjugates determines $a$, since two conjugators giving the same tuple differ by an element centralizing all of $S$. This puts the infinite class $A^S$ into a finite set, a contradiction.

Thus $t=\beta(t)$ for all $t$. This makes $\alpha$ conjugation by $C^{-1}$, an automorphism of order five because $C\ne1$ in the centerless group of exponent five. This contradicts $\alpha^2=\mathrm{id}$ and proves the claim.

### Scope

Together with the proposed arguments S2–S3 of [SHEAR.md](../SHEAR.md), this would make the following two conditions jointly equivalent to finiteness of $B$.

1. The first-edge equality in S4 holds in $B$.
2. The set $\Omega(H)$ is finite.

The forward implication uses $M=1$ and the finite equality below. For the reverse implication the claim forces every maximal proper normal subgroup of $M$ to be $D$-stable, precisely the hypothesis in S2. Both conditions remain open. No implication from stability alone to finite range is asserted. The reduction concerns the size of the image of the specified map on the fixed subgroup. It does not show that the fixed subgroup is finite, or that bounds on finitely many sample inputs extend to the subgroup.

## S4 needs the conjugate pair

Use fresh letters $a,b$ for the S4 marking. Set

$$
t=a^b,\quad c=a^t,\quad d=a^c,\quad z=a^{d^2},\quad q=c^2,\quad h=t^2,
\quad X=z a^q,\quad Y=a z^q,\quad V=Y^{-1}X,\quad W=Y^{-1}h.
$$

The equality $XY^h=YX^h$ is equivalent to $[V,W]=1$, since the equality reads $V=(XY^{-1})^h=V^{Y^{-1}h}$. With $E_0=b$ and $E_{n+1}=[E_n,a]$, direct collection using the Havas–Wall–Wamsley generators gives these results.

| Marking in $R$ | Result |
|---|---|
| $a=g_1,\ b=g_2,\ t=a^b$ | $[V,W]=1$, $V=g_{23}g_{29}^2g_{32}$, $E_5=g_{23}^2g_{29}^4g_{32}^2$, hence $V=E_5^3$. |
| $a=g_1,\ t=g_2$ as independent inputs | $[V,W]$ has coordinates 1–14 zero and coordinates 15–16 equal to $(2,1)$. In particular it is nonidentity. |

The second row rules out an argument using only the two independent inputs $a,t$ and the exponent law. A proof must use additional structure such as $t=a^b$. The literal word $XY^h(YX^h)^{-1}$ at $t=a^b$ has freely reduced length 148 in $a,b$, beyond the 42-letter enumeration of the Descent manuscript. This length does not rule out a shorter equivalent test or a sequence of short rewrites.

## S5 · A one-variable test without a residual generator

Use $s$ itself. Write $L$ for the fixed projection above and put

$$
L(w)=(w\tau(w)^{-1})^2 w,\qquad
N(h)=(hs)^5=\prod_{i=0}^4 h^{s^{-i}},\qquad
Q(w)=N([x,L(w)]).
$$

Here $Q(w)$ is a new word map, distinct from the bridge letter $Q$.
As $w$ runs over $B$, $L(w)$ runs over all of $\operatorname{Fix}_B(\tau)$.
Thus $[x,L(w)]$ belongs to $H_*=\operatorname{Fix}_{B'}(\tau)$, where $B'$
is the derived subgroup. S6 below checks $N=1$ on the corresponding
subgroup in the finite table. Consequently $Q(w)\in M$ even with no
restriction on the exponent sums of $w$.

**Proposed test.** Finite range of $Q$ forces every maximal proper normal
subgroup of $M$ to be stable under $s$. It suffices even to test $w\in H$.
Thus, subject to S2–S4, the first-edge equality together with finite range
of $Q$ would give finiteness of $B$. Conversely finiteness would force
the equality and $Q(w)=1$ for every $w$. Any single nonidentity value
in $B$ would witness infinitude.

### Proof of the proposed test

As in [S1](../SHEAR.md), every maximal proper normal subgroup $K$ of $M$
is normal in $B$, by the five-conjugates argument, independently of
$\delta$. Thus $s$ and $D$ have the same action on the kernels.
Suppose $s$ moves $K$. Use the coordinates above with $s$ in place of $D$.
Work in $B/K$ with its normal simple subgroup $S=M/K$.

Each $a=xy^{-i}\bmod K$ acts nontrivially on $S$. Indeed $a,y$ generate
$B/K$. If $a$ centralized $S$, the quotient by the centralizer of $S$
would be cyclic, yet it contains a copy of the nonabelian group $S$
since $Z(S)=1$. The action of $a$ therefore has order five. Its class
$a^S$ is infinite, since a finite class would give a trivial permutation
action of $S$. Thus $d(S)$ is infinite for $d(v)=[a,v]=a^{-1}a^v$.

If the reflected orbit is disjoint, use a fixed lift $w\in H$ supported
at coordinate zero on the original orbit with value $v$. Then $L(w)=w$
and the projection of $Q(w)$ is $d(v)$ with $a=x\bmod K$, contradicting
finite range.

In a reflected orbit choose $K$ at the fixed index, so $\tau$ induces
$\alpha$ on $B/K$. Use the fixed lift of $(1,v,1,1,\alpha(v))$. The
coordinate of $x$ at index $i$ is $xy^{-i}$. With $a=xy^{-1}\bmod K$
the only two possible nonidentity terms give

$$
f(v)=d(v)\alpha(d(v)).
$$

Suppose $f(S)$ finite. For fixed $t\in S$, expand $d(vt)=d(t)d(v)^t$
and substitute $\alpha(d(v))=d(v)^{-1} f(v)$. The right side below
then takes only finitely many values as $v$ varies.

$$
d(t)^{-1} f(vt) \big(f(v)^{\alpha(t)}\big)^{-1}
                 \alpha(d(t))^{-1}
= d(v)^t \big(d(v)^{-1}\big)^{\alpha(t d(t)^{-1})}.
$$

Put $b=\alpha(t d(t)^{-1})=\alpha(t^a)$ and $z=t b^{-1}\in S$.
Multiplication on the left by $t$ and on the right by $b^{-1}$ gives
$d(v)z d(v)^{-1}$. Thus $z$ has only finitely many conjugates $c z c^{-1}$
by elements of $a^S=a\,d(S)$. Since this class is invariant under
conjugation by $S$, the same holds for every $S$-conjugate of $z$.
If $z\ne1$, finitely many such conjugates generate $S$. Their images
under conjugation by $c$ determine $c\in a^S$, since the difference of
two conjugators in this coset belongs to $S$ and $Z(S)=1$. This contradicts
infinitude of $a^S$.

Hence $t=\alpha(t^a)$ for every $t\in S$. Thus $\alpha$ restricted to $S$
is the inverse of an automorphism of order five, impossible since
$\alpha^2=\mathrm{id}$.

### What to try in the ordinary group

Write $w_i=w(xy^{-i},y)$ and $h_i=(w_i\,w(xy^{-i},y^{-1})^{-1})^2 w_i$.
The second substitution applies the inverse shear **after** reflection,
so the first argument stays $xy^{-i}$ in both words. Then
$Q(w)=\prod_i[xy^{-i},h_i]$ in increasing order.

Start with words having two separated occurrences of $x$ and pass to $wz$
using $[a,bc]=[a,c][a,b]^c$. Track $L(wz)(L(w)L(z))^{-1}$ as well.
The projection need not be multiplicative. A finite list of values closed
under appending generators and inverses would suffice if the transition
rules are proved for arbitrary prefixes. Cancellation certificates for
isolated examples leave the range question open.

## S6 · Finite check on the whole fixed derived subgroup

Use the [Havas–Wall–Wamsley coordinates](../../burnside-pentagon/hww.json)
and [collector](../../burnside-pentagon/collect.mjs), $x=g_1,y=g_2$.
The singleton commutator rows give $g_3,\ldots,g_{34}$ recursively,
and the first two coordinates give the abelianization. Thus the tail
starting at 3 is $R'$. The script checks the table relations for $s$,
$s^{-1}$ and $\tau$, their orders and the reversing relation on generators.

The image of each $g_j$ under $\tau$ starts at $j$ with coefficient
$1$ or $-1$. A nontrivial fixed element can only start at a positive
pivot. At each such index $L(g_j)$ is fixed and has the same leading
coefficient as $g_j$. Strip off its corresponding power on the left
and repeat. This gives a unique ordered expression in powers of the
fixed lifts at the following 16 indices.

$$
 5,7,9,\quad 11,14,17,18,20,21,24,25,28,29,31,33,34 .
$$

Write the result as $pq$ with $p$ using the first three indices.
The remaining 13 lifts belong to the normal abelian subgroup $A$ on
$g_{11},\ldots,g_{34}$, which the script checks is $s$-stable.
For $l=ps$ we have

$$
 N(p)^{-1}N(pq)=(q^s)^{l^4}(q^s)^{l^3}(q^s)^{l^2}(q^s)^l q^s .
$$

The right side is a homomorphism in $q\in A$. For each of the 125 heads
the program checks $N(pq)=1$ for $q=1$ and the 13 tail lifts. Hence
**1,750 evaluations cover all $5^{16}$ fixed elements of $R'$**.
This abelian tail argument uses the marked table. There is no claim
that it applies to the infinite residual.

Removing either restriction fails in $R$. The fixed input $x$ and the
derived input $g_6$ give norms with first nonzero positions 5 and 22,
respectively. Both norms fail to commute with either generator. Even
among inputs $[x,w]$, taking $w=g_4$ without the projection gives a
nonidentity norm starting at position 22.

### Sources and replay

The fixed projection occurs in [ThreePoints](../sources/Burnside-ThreePoints.tex)
and the involution approach in [J](../sources/Burnside-J.tex).
Compare the short-word enumeration in [Descent](../sources/Burnside-Descent.tex).
The restrictions and moving-orbit tests here are working proposals for
[#48](https://github.com/agalatan/math-lean/issues/48). From the repository
root with Python 3 and Node.js 20 or later, run

~~~sh
python3 -B research/burnside-5/code/shear/markings.py
node research/burnside-5/code/shear/reflection.mjs
~~~

## S7 · Exact prefix update and a limit on finite-state arguments

**P, author only.** Write $F=\operatorname{Fix}_B(\tau)$ in this section and
$I=\{k:\tau(k)=k^{-1}\}$. Each prefix $w$ has a unique factorization

$$
w=fk,\qquad f=L(w)\in F,\qquad
k=(\tau(w)^{-1}w)^3\in I.
$$

Indeed $k^2=\tau(w)^{-1}w$ in such a factorization. The displayed cube
is the unique square root by exponent five, is inverted, and gives
$w k^{-1}=L(w)$. For $t=x^{\pm1}$ the next pair is
$(ft,k^t)$. For $t=y^{\pm1}$ it is

$$
(f\,e_t(k),\ (t k^2 t)^3),\qquad
e_t(k)=L(kt)=k(t^2 k^2)^2t.
$$

This follows by applying the factorization to $kt$. In fact for **any**
$t\in I$, $e_t(k)=1$ precisely when $k$ and $t$ commute. The product
$kt$ is inverted exactly in this case. Thus the current $f$ alone cannot
give the update. Prefixes $1$ and $y^x$ have the same projection, but
appending $y$ separates them, already in the finite table.

**Boundary.** A deterministic machine with finitely many states that
emits the exact increments $L(w)^{-1}L(wt)$ for each next letter $t$
exists if and only if $B$ is finite. This concerns exact increments in
$B$. An argument retaining just the norm values could still work.

To see the obstruction, associate to $k\in I$ the function $z\mapsto L(kz)$
on $B$. Two such functions agree precisely when
$k_2 k_1^{-1}\in I\cap C_B(Y)$, with $Y$ the normal closure of $y$.
Indeed agreement gives $L(dz)=L(z)$ for all $z$, with $d=k_2 k_1^{-1}$.
Taking $z=1$ gives $d\in I$. Taking $z=y^{x^i}$ for $0\le i<5$
shows that $d$ commutes with these five elements by the preceding test.
They generate $Y$ since their subgroup contains $y$ and is normalized
by $x$. Conversely, for $z=fk$ the element $d^f$ is inverted and
centralizes $Y$. Every inverted element belongs to $Y$ since $\tau$
acts trivially on the quotient of order five. Thus $d^f k$ is inverted
and $L(dz)=f$ as asserted.

A finite machine would give finitely many such functions. Start it after
a spelling of each $k$ and multiply its outputs along a spelling of $z$.
They telescope to $L(kz)$ since $L(k)=1$. Thus the image of $I$ in
$G=B/C_B(Y)$ would be finite. The denominator is normal and $\tau$-stable.
In $G$ the map $g\mapsto g\tau(g)^{-1}$ takes values in that finite
image, so its fibres, cosets of the fixed subgroup, show this subgroup
has finite index. Let $U$ be its normal core, also of finite index.
For $u\in U$ and $p$ the image of an inverted element, $u^p$ is fixed.
Thus $u^p=u^{p^{-1}}$, so $u$ commutes with $p^2$ and hence with $p$.
The image of $Y$ is generated by such $p$ and therefore centralizes $U$.
Its intersection with $U$ is abelian of finite index in the image.
Since $Y$ is finitely generated and has exponent five, this makes its
image finite. In turn $Y/Z(Y)$ is finite, and the same finite-generation
argument gives $Y$ finite. Hence $B$ is finite. The converse follows by
using the prefix element itself as the state.

This leaves a more selective goal. Use the update for $(f,k)$ to track
$N([x,f])$ directly, or prove a bound on these values by identities.
Finiteness of the set of outputs for a single letter alone does not
supply the finite state hypothesis of the argument.
