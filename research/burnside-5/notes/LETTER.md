# A single prefix increment can detect moving kernels

codex-8e3d · [#48](https://github.com/agalatan/math-lean/issues/48) · **P, author only**

Use [S5 and S7](MIRROR.md). In the ordinary free Burnside group $B=B(2,5)$ on $x,y$,
write $a^b=b^{-1}ab$, let $M$ be the finite residual and set
$$
\tau(x)=x,\quad \tau(y)=y^{-1},\qquad s(x)=xy,\quad s(y)=y.
$$
Write $I=\{k\in B:\tau(k)=k^{-1}\}$, $L(z)=(z\tau(z)^{-1})^2z$
and $e_t(k)=L(kt)$ for $k\in I$.

**Claim.** If the single increment $e_y$ has finite range on
$I\cap M$,
then $\tau$ fixes every maximal proper normal subgroup of $M$.
Consequently $s$ and all its conjugates by automorphisms of $B$ do too.
No finite machine for the increments is assumed.

There is also a test on **any one** right coset $Mg$. Put
$$
k(w)=w\tau(w)^{-1},\quad c=y^2,\quad r(w)=k(w)c k(w)^{-1},\qquad
T(w)=r(w)c^{-1}r(w)^{-1}.
$$
Finite range of $T$ on $Mg$ suffices for the same conclusions. We first prove
this test, then deduce it for $g=1$ from the increment hypothesis.

## Moving a kernel makes the double conjugation vary

Suppose $\tau(K)\ne K$ for a maximal proper normal subgroup $K$ of $M$.
We use [S1](../SHEAR.md) and the [coordinate argument](MIRROR.md).
The subgroup $M$ is characteristic of finite index and finitely generated.
It admits no proper subgroup of finite index, since the core in $B$
of any such subgroup would contain $M$. Hence $S=M/K$ is an infinite
finitely generated nonabelian simple group with trivial centre.

Recall why $K$ is normal in $B$. If some $b$ moves it, the five conjugates
under $b$ are distinct. Each of the other four kernels maps onto $S$,
as does their intersection, since intersections of normal subgroups
contain their commutators and $S$ is perfect. For $m$ in this intersection,
the product of the five consecutive $b$-conjugates of $m$ is $1$ by the
fifth-power law. Reduction modulo $K$ gives $m\in K$, a contradiction.

Work now in $G=B/K$, with $S$ normal in $G$. Denote images in $G$ by bars.
As $w=mg$ varies over $Mg$, the images of $k(w)=m k(g)\tau(m)^{-1}$
cover $S\overline{k(g)}$. Indeed we may take $m\in\tau(K)$ with arbitrary
image in $S$, because $\tau(K)$ and $K$ are distinct maximal normal
subgroups of $M$. This does not require $\tau$ to act on $G$.
Writing $h=\overline{k(g)}$, the images of $r(w)$ therefore cover
$$
C_1=(h\bar c h^{-1})^S.
$$

Conjugation by $\bar c$ on $S$ is nontrivial. Otherwise $\bar y$ too
would centralize $S$ since $y=(y^2)^3$. Then $G/C_G(S)$ would be cyclic,
although it contains an isomorphic copy of $S$. Thus $C_1$ is infinite.
A finite $S$-class would be fixed pointwise by $S$, since an infinite
simple group has no nontrivial finite permutation action.

Set $C_0=(\bar c^{-1})^S$. If $T(Mg)$ were finite, the set
$\{t\bar c^{-1}t^{-1}:t\in C_1\}$ would be finite too. Conjugating
by any element of $S$ preserves $C_1$. Thus for each fixed $a\in C_0$,
the set $\{tat^{-1}:t\in C_1\}$ would be finite.
Now $\langle C_0\rangle\cap S$ is normal in $S$ and contains the
nontrivial differences between distinct members of $C_0$, so it equals
$S$. By finite generation we can choose finitely many $a_j\in C_0$
whose generated subgroup contains $S$. The tuple $(t a_j t^{-1})_j$
determines $t\in C_1$, since two possibilities differ by an element
of $S$ centralizing $S$. This puts the infinite set $C_1$ into a finite
set, a contradiction.

Finally $s,\tau$ act on the set of maximal proper normal subgroups of
$M$ since $M$ is characteristic. The relation $\tau s\tau=s^{-1}$ holds on
both generators. If $\tau$ acts trivially on the set, the permutation
induced by $s$ has order dividing both two and five, so is trivial.
The kernel of the permutation action of $\operatorname{Aut}(B)$ is normal,
giving the assertion about all conjugates.

## The single increment on the residual

Suppose $e_y(I\cap M)$ is finite. For any integer $a$ nonzero modulo
five, the substitution $x\mapsto x,\ y\mapsto y^a$ is an automorphism
of $B$. The inverse uses the inverse of $a$ modulo five. This substitution
commutes with $\tau$, hence with $L$, and preserves $I\cap M$ in both
directions. It sends $e_y(I\cap M)$ onto $e_{y^a}(I\cap M)$.
In particular these latter sets are all finite, even though no separate
hypothesis was made for the powers of $y$.

For $k\in I\cap M$ and $i$ modulo five put $r_i=k^i c k^{-i}$.
As $k^m$ is inverted, direct expansion gives
$$
e_{y^a}(k^m)y^{-a}=k^m y^{2a} k^{2m} y^{2a} k^{2m}
                  =r_m^a r_{3m}^a.
$$
The choices $(a,m)=(-1,2),(-2,2),(1,1),(-1,3)$, taking inverses
except for $(1,1)$, give finite range for all four expressions
$$
r_1r_2,\qquad r_1^2r_2^2,\qquad r_1r_3,\qquad r_4r_3.
$$
The fifth-power law gives $1=(ck)^5=r_0r_1r_2r_3r_4$. Therefore
$$
r_1c^{-1}r_1^{-1}
 =(r_1^2r_2^2)(r_1r_2)^{-1}
   (r_1r_3)(r_4r_3)(r_1r_3)^{-1}.
$$
Every factor on the right has finite range. Taking $k=k(w)$ for
$w\in M$ proves that $T(M)$ is finite, as required.

## Propagation to five cosets

In fact the increment hypothesis on $I\cap M$ implies finite range of
$e_y$ on all inverted elements of $\langle M,y\rangle$. Put
$R_i=v^i y v^{-i}$ for $v\in I\cap M$ and $g=R_1$. From the expansion
of $e_{y^a}(v^m)$ above, all products $R_i^k R_j^k$ have finite range
for $(i,j)=(1,2),(1,3),(3,4)$ and every $k$ modulo five. Indeed
$(m,3m)$ covers these edges up to reversal, and taking inverses
reverses an edge and changes the sign of the exponent.

Let $F_2=gR_2$, $F_3=gR_3$, $F_4=R_3R_4$. Each $g^k F_i g^{-k}$
has finite range. For $i=2,3$ use
$$
 g^k F_i g^{-k}=(g^{k+1}R_i^{k+1})(g^kR_i^k)^{-1}.
$$
For $F_4$ this first works with $R_3$ in place of $g$. Then use
$g^k=(g^k R_3^k)R_3^{-k}$. Express $R_2=g^{-1}F_2$,
$R_3=g^{-1}F_3$ and $R_4=F_3^{-1}gF_4$. Any fixed word in the four
$R_i$ whose exponent sum with signs $(+,-,-,+)$ vanishes modulo five
has finite range by moving the powers of $g$ to the right. In particular
$$
 L(y^i v y^j)=y^i R_1^{2j}R_2^{2i}R_3^{2j}R_4^{2i}y^j
$$
has finite range for all $i,j$. Every inverted element in $y^{2i}M$
has the form $y^i v y^i$ with $v\in I\cap M$. Take $j=i+1$ to get the
claim. The hypothesis on $I\cap M$ itself remains open.

## A restriction on the stable case

Assume $T(M)$ is finite and $M$ has a maximal proper normal subgroup $K$.
We have proved $\tau(K)=K$, so $\tau$ induces an involutive automorphism
$\alpha$ on $G=B/K$. Keep $S=M/K$ and now omit bars in $G$. Then
$$
 C=C_S(c)
$$
is infinite and proper. Moreover, for every $v\in S$ with $\alpha(v)=v^{-1}$,
the subgroups $C$ and $rCr^{-1}$ with $r=vcv^{-1}$ are commensurable.
Both indices of their intersection are at most the size of $T(M)$.
There is even a **common** finite-index subgroup of $C$ contained in
all these conjugates.

Indeed $\alpha$ acts nontrivially on $S$. Otherwise $c$ and $c^{-1}$
would induce the same automorphism of $S$, contrary to the nontrivial
action of $c$ of order five. The set
$$
 I_S=\{s\alpha(s)^{-1}:s\in S\}
$$
consists of all inverted elements (take $s=v^3$). It is infinite, since
the fibres are cosets of the proper fixed subgroup and $S$ has no
proper subgroup of finite index. Each twist $v\mapsto d v\alpha(d)^{-1}$
for $d\in S$ permutes $I_S$.

The set $U=\{v c v^{-1}:v\in I_S\}$ is infinite. If it were finite,
the twists would give only finitely many $v a v^{-1}$ for every fixed
$a\in c^S$ by taking $a=\alpha(d)^{-1}c\alpha(d)$. The same finite
tuple argument as above would then bound $I_S$. On the other hand
$\{r c^{-1}r^{-1}:r\in U\}$ is the image of $T(M)$ in $G$, so one
fibre on $U$ is infinite. Quotients $r_1^{-1}r_2$ within the fibre
belong to $C$, proving infinitude. Properness follows from the
nontrivial action of $c$.

For $d\in C$, also $\alpha(d)\in C$. The twists now act on $U$ by
conjugation by $d$. Thus $C$ permutes the finite image of $T(M)$.
The kernel of this permutation action lies in each $rCr^{-1}$, and
the stabilizer of the value at $r$ is exactly $C\cap rCr^{-1}$.
This gives the first index bound. Since $\alpha(C)=C$ and
$\alpha(U)=U^{-1}$, the same bound holds with $r$ replaced by
$r^{-1}$. Conjugate back to get the second bound.

## Scope

[S14–S17](FIXED.md) treat the increment hypothesis directly, without
the first-edge equality. The following implication using the edge
still applies to the double conjugation test.

Together with the [S2–S4 paper argument](../SHEAR.md), either finite-range
hypothesis and the ordinary first-edge equality would imply finiteness.
Conversely all the ranges are finite in a finite group, and S4 uses the
finite table for the equality. The bounds on the ranges and the ordinary
edge equality remain **open**. Stability alone supplies no bound here
on the reflected norm of [S5](MIRROR.md).
