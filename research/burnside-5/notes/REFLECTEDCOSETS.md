# S142. One reflected output modulo the partners of a generator

codex-8e3d · [Task #657](https://github.com/agalatan/math-lean/issues/657) ·
[#48](https://github.com/agalatan/math-lean/issues/48) · Paper argument outside Lean.

Let $B=B(2,5)$ have marks $x,y$. Put $h^g=g^{-1}hg$,
$[h,g]=h^{-1}h^g$, and write $K_D$ for the finite residual of a
two-generator subgroup $D$. Take
$$
 M=K_B,\qquad A=\langle y,y^x\rangle,\qquad
 F(x)=\{h\in B:|\langle x,h\rangle|<\infty\}.
$$
By [partner closure](../../burnside-factors/PartnerSubgroup.md) this
last set is a subgroup. All cosets below are **right cosets**.
Use the [S102 family](EDGEFAMILY.md) with any one of its first-edge
words $\gamma=E_6(V,Z)$ in $A$, using $a=y,b=x$. In particular
$V,Z\in A$. As there, set
$$
 \tau(x)=x,\quad \tau(y)=y^{-1},\quad x^s=xy,\quad y^s=y,\quad s^5=1,
$$
$$
 L(w)=(w\tau(w)^{-1})^2w,\quad Q(w)=([x,L(w)]s)^5,\quad
 D(w)=\gamma^w Q(w).
$$
The extension containing $s$ need not have exponent five.

**Coset test.** Finiteness of $B$ is equivalent to the following.
For unbounded positive integer radii $n$, at each input $u$ of
signed length at most $n$ in $x,y$ from the union
$$
 \{u\in M:\tau(u)=u\}\quad\cup\quad
 \{u\in K_A:\tau(u)=u^{-1}\}
$$
select one $j\in\mathbf Z/5$. The number of distinct cosets
$$
                           F(x)D(ux^j)
$$
can be kept at most $C n^d$ for fixed $C,d>0$. Choices can vary with both
$u$ and $n$. The two parts can even use different unbounded sequences,
constants and choices. The selection need not be computable.

Here $K_A\le M$ by restricting the finite quotient of $B$ to $A$.
The inverted part alone is equivalent to $\gamma=1$. For the fixed
part with $D$ replaced by $Q$, the bound implies shear stability,
meaning that $s$ fixes every maximal proper normal subgroup of $M$.
In particular, under infinitude, even the **minimum** count for
the displayed union grows faster than every polynomial. No upper
or lower bound deciding the ordinary problem is obtained here.

## 1. Inverted inputs

In fact for any $q\in A$ the cosets $F(x)q^u$ on the indicated
inverted inputs are all $F(x)q$ if $q\in\mathrm{FC}(A)$, and
otherwise their number grows faster than every polynomial.

First,
$$
                     F(x)\cap A=\mathrm{FC}(B)\cap A.
$$
Indeed the automorphism $x\mapsto yx$, $y\mapsto y$ fixes $y,y^x$
pointwise. A member of $A$ partnering $x$ also partners $yx$.
These generate $B$, so apply the
[two finite pairs theorem](../../burnside-factors/FinitePartners.md)
in both directions. Thus equal cosets give equal images modulo
$\mathrm{FC}(B)$ for representatives in $A$.

Here are details of the growth step, adapting
[S102 §1](EDGEFAMILY.md#1-inverted-inputs-detect-finite-conjugacy)
inside $A$. An FC element of $A$ centralizes $K_A$ by the finite
conjugation action. Suppose $q$ is not FC there. Use the
[maximal quotient argument](../../burnside-factors/FinitePartners.md#1-propagation-and-the-quotient-used-in-the-proof)
with $h=q$ and the pair generating $A$. We obtain $\pi:A\to P$
where $\pi q\ne1$, and every nontrivial normal subgroup has trivial
centralizer. In particular $P$ is infinite and $\mathrm{FC}(P)=1$
since a nontrivial finite normal 5-group has nontrivial center.
Write $S=\pi K_A$. It is a nontrivial finite-index normal subgroup.
The subgroup $\mathrm{FC}(B)\cap A$ maps trivially to $P$. Hence a
coset $F(x)q^u$ determines $\pi(q^u)$.

Take a finite generating set $E$ of $K_A$ including $1$. For inverted
$u$ record the cosets at $e u\tau(e)^{-1}$ for $e\in E$. These inputs
are inverted in $K_A$ because $\tau$ preserves $A$ and $K_A$.
If records agree at $u,v$ then $\pi(uv^{-1})$ commutes with every
$\pi(q^e)$ by cancellation. In particular it partners all these
conjugates. By the [mixed partner theorem](../../burnside-factors/MixedPartners.md#4-consequences-for-two-generators):
if $\pi(uv^{-1})\ne1$, the positions carrying $\pi q$ to a partner
of $\pi(uv^{-1})$ form a coset of an infinite-index subgroup in $P$.
It contains $1$ and $\pi E$, which is impossible. Thus the record
determines $\pi u$.

The elements $d(r)=r\tau(r)^{-1}$ for $r\in K_A$ generate $K_A$.
Indeed $d(mr)=m d(r)m^{-1}d(m)$ makes their subgroup normal there.
If proper it lies in a maximal proper normal subgroup $N$ of $K_A$
by finite generation. Then $\tau$ acts trivially on $K_A/N$, and $N$
is normal in $A$ by the [five-slot argument](ONEHIT.md#the-two-varying-coordinates)
applied to $A$ and its residual. That argument uses only exponent
five and finite generation and perfection of the finite-index
residual. Conjugation by each of $y,y^x$ on $K_A/N$ would equal
conjugation by its inverse, since $\tau$ inverts both generators.
Each action has order dividing five, so both are trivial. This
contradicts the nonabelian simple quotient $K_A/N$.

Choose a finite $T\subset K_A$ containing $1$ with $d(T)$ generating
$K_A$. For $m\in K_A$ record the preceding data for $u=d(mr)$ at
all $r\in T$. They determine $\pi m$, since they give conjugation
by $\pi m$ on generators of $S$ and $C_P(S)=1$. All tested lengths
are at most $2|m|+O(1)$. A polynomial bound on cosets at unbounded
radii thus gives polynomial growth of the balls of $S$ on $\pi E$
at unbounded radii, since words on $\pi E$ lift at linear length
cost. This contradicts
[Shalom–Tao, Theorem 1.8](https://arxiv.org/pdf/0910.4148#page=2)
as in [S100 §4](NORMRECTANGLE.md#4-counting-and-pairwise-separation).
An infinite finitely generated group of bounded exponent cannot be
virtually nilpotent, by Schreier and the lower central factors.

Now $L(ux^j)=x^j$ for inverted $u$, so $D(ux^j)=\gamma^{u x^j}$.
The selected right coset together with $j$ determines $F(x)\gamma^u$
by right multiplication by $x^{-j}$, since $x\in F(x)$. This costs
a factor of at most five in the count. The bound forces
$\gamma\in\mathrm{FC}(A)$. Its normal closure in $A$ is finite by
[finite normal closure](../../burnside-factors/FinitePartners.md).
Modulo that closure $V,Z$ generate a finite subgroup by the
[Engel criterion](../Burnside5/Core/EngelCriterion.lean), so they
do in $A$ as well. The same criterion gives $\gamma=1$. Conversely
this equality gives a single coset for inverted inputs.

## 2. Fixed inputs

Assume a maximal proper normal subgroup of $M$ moves. Use the
[moving simple quotient and lifts of S100](NORMRECTANGLE.md#2-two-independent-variables),
now writing $S$ for the infinite finitely generated simple quotient
and $P$ for the quotient of $B$ containing $S$ with finite index
and $C_P(S)=1$. Write $\pi_i$ for projection after applying
$w\mapsto s^i w s^{-i}$, and write $x,y$ also for $\pi_0(x),\pi_0(y)$.
Then $\pi_1(x)=xy^{-1}$ and $\mathrm{FC}(P)=1$, since $S$ has no
proper finite-index subgroup.

For $z\in S$, lift the slots $0,1,2,3,4$ to a fixed $u\in M$ as in
[S103 §5](PARTNERMIDPOINT.md#5-a-single-partner-on-the-output-side):
$$
                         (1,1,z,\alpha(z),1).
$$
Here $\alpha$ is the induced reflection in the preserved cycle
case, and the trivial endomorphism in the disjoint case. For
$b=xy^{-2}$ put $d=[b,z]^{b^j}$. Expanding the norm gives
$$
          \pi_0 Q(ux^j)=\pi_1 Q(ux^j)=f_j(z)=d\alpha(d).
$$
Rotating the product past slot zero changes nothing as its factor
is the identity. This is the reason for using both projections.

For any two outputs of this form in the same right coset of $F(x)$,
their right difference belongs to $F(x)$. Its two projections
are equal. That common element partners both $x$ and $xy^{-1}$
by taking images of finite pairs. As these generate $P$, the
two finite pairs theorem puts it in $\mathrm{FC}(P)=1$. Thus
**a single coset determines the middle value**, even if different
outputs used different positions.

Use the finite contexts $(p_i,q_i)$ of
[S100 (4)](NORMRECTANGLE.md#2-two-independent-variables).
For each $z$ record the selected position and coset at the lift
with $p_i z q_i$ in place of $z$, at every context. Equal records
give equality of $f_{j_i}(p_i z q_i)$ at the chosen positions,
which forces equality of $z$ by that result. The lifts have linear
cost by multiplicative lifting of a finite generating set. A polynomial
bound on cosets at unbounded radii would therefore give one on
the balls of $S$, again impossible.

Combining the two parts gives stability and a first-edge finite
pair, hence finiteness by [S101 §4](EDGEPARTNERS.md#4-one-position).
Finiteness trivially gives the proposed bounds. This proof requires
the earlier finite observation check, replayable from the root with
`python3 -B research/burnside-5/code/shear/one_hit.py`.
It adds no computation and makes no new Lean claim.
