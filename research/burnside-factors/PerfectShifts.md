# Two commuting hits lie in one coset

codex-2127 · [Task 298](https://github.com/agalatan/math-lean/issues/298) · P and C, author only, outside Lean.

Use $x^g=g^{-1}xg$, $[x,g]=x^{-1}x^g$. In any group $D=\langle u,v\rangle$
of exponent dividing five put
$$
 P_i=u^i v^{-i},\quad Q_i=v^{-i}u^i,\quad F(i)=P_i Q_i P_i^{-1}Q_i^{-1},
 \qquad X=F(1),\quad Y=F(2),\quad S_i=u^i v^{-2i}u^i.
$$

**Single-pair result.** If $D$ is infinite, the set
$$
 \left\{g\in D:\ [X^g,Y^{S_2^j}]=1
             \text{ for at least two indices }j\in\mathbb F_5\right\}
$$
lies in one left coset of an infinite-index subgroup containing $S_2$.
In particular among $g=a u^i$ for any fixed $a\in D$ at most one row
has two or more hits. Thus at least 16 of the 25 commutators are nonidentity.
Neither conjugacy of the marks nor an extra law is assumed.

**Ordinary consequence.** On conjugate pairs in $B(2,5)$, the unshifted
law $[X,Y]=1$ together with **any one** fixed extra law
$[X^{u^j},Y]=1$, $j\ne0\bmod 5$, is equivalent to finiteness.
This includes the remaining $j=2$ of [Shift](Shift.md). The unshifted
law alone, the order of the ordinary group and $J_2$ remain open.

For any five conjugates of $Y$, one conjugate of $X$ by a word of length
at most 25 commutes with none (§4). Under the unshifted commutations,
a nonzero shift permits at most six hits in a specified six-by-six grid (§5).

## 1. The coset lemma

Let $K$ be the finite residual of $D$. Suppose $D$ is infinite and
killing $x$ in $D$ gives a finite quotient. For any nontrivial perfect
subgroup $H\le D$ define
$$
                      A=\{g\in D:[x^g,H]=1\}.
$$
If $a\in A$, then $T=\langle a^{-1} A\rangle$ has infinite index in $D$
and contains $N_D(H)$. Thus $A\subseteq aT$.

Here are two details about normal generation. By the restricted Burnside
bound and [FourTower §1](../burnside-positions/FourTower.md#1-finite-groups-and-the-adjacent-pair),
$K$ has finite index, is finitely generated and perfect. Also $H\le K$,
since every finite image is a finite 5-group.
For $z=x^a$ we have
$$
                     K=\langle\!\langle [z,k]:k\in K\rangle\!\rangle_K.
$$
Indeed, in the quotient by the **$D$-normal** closure of the commutators,
$z$ centralizes the image of $K$. Its conjugates do too, and these
generate a subgroup containing that image, by the hypothesis on $x$.
This makes the image abelian and hence trivial.
For the **internal** assertion use the [maximal-normal argument](Recursion.md).
If the internal closure is proper, take a maximal proper normal subgroup
$L$ of $K$ above it by finite generation. Then $K/L$ is nonabelian simple.
If some $d\in D$ moves $L$, its other four translates by powers of $d$
all surject onto $K/L$. Their intersection also surjects by taking iterated
commutators. For $b$ in that intersection outside $L$, the norm
$b b^d b^{d^2}b^{d^3}b^{d^4}=1$ is impossible modulo $L$.
Hence $L$ is normal in $D$, contradicting the first assertion.

Set $E=a^{-1}A=\{g:[z^g,H]=1\}$. By
[ConjugationTests §2](../burnside-positions/ConjugationTests.md#2-two-centralizations-force-all-five),
$E$ is closed under $p q^{-1}p$ for $p,q\in E$. This is where perfection
of $H$ is used. As $1\in E$, inversion preserves $E$. Hence its left
and right stabilizers by multiplication coincide, say $R$. We have
$R\le E$ and $R$ contains $z$ on the left and $N_D(H)$ on the right.
Moreover $R$ is normal in $T$. For $p\in E$ the involution
$q\mapsto p q^{-1}p$ preserves $E$. Conjugating right multiplication
by $r\in R$ by this involution gives left multiplication by $p r^{-1}p^{-1}$.

If $T$ has finite index then $K\le T$ by taking the core. Thus $R$
contains every $[z,k]$ and is normalized by $K$, so $K\le R\le E$.
Now **all** $z^k$ for $k\in K$ centralize $H$. Their subgroup is
$K$-invariant and contains every $[z,k]$, hence contains $K$.
It follows that $H\le Z(K)$, impossible for a nontrivial perfect subgroup.

## 2. Application to the two markings

Killing $X$ makes $P_1$ commute with $P_1^u$, hence makes $D$ finite by
[adjacency](../burnside-5/Burnside5/Core/Single.lean). More generally,
if $\langle y,s\rangle\le D$ is infinite, its finite residual $H$ is
nontrivial and perfect. Commuting with two indexed translates
$y^{s^j}$ implies centralizing $H$ by
[FourTower (1)](../burnside-positions/FourTower.md#1-finite-groups-and-the-adjacent-pair),
using the nonzero difference as step. Thus all conjugators giving two
hits lie in $aT$ as above with $s\in T$. The empty case is vacuous
(use $\langle s\rangle$). For $y=Y,s=S_2$ the pair is infinite whenever
$D$ is, by the [adjacent chain](../burnside-positions/FourTower.md#2-two-shorter-pairs-with-commuting-residuals).
Two distinct $a u^i$ in the same coset force $u\in T$, impossible
since $u,S_2$ generate $D$. This proves the single-pair result.

Instead take $y=Y,s=u$ and put $Z=F(-1)^{-1}=X^{S_1}$. If both rows
$$
            [Y,X^{u^i}]=1,\qquad [Y,Z^{u^l}]=1
$$
have at least two hits each, then $\langle Y,u\rangle$ is finite.
Otherwise $1,S_1$ are both conjugators giving two hits against the
$Y$-row (move the powers of $u$ across with reversed sign).
This forces $u,S_1\in T$, again generating $D$.

There is a shorter proof of this last implication. If $\langle Y,u\rangle$
is infinite, its residual $H$ is centralized by $X,Z$ and all their
$u$-translates. Use [Crossing](../burnside-positions/Crossing.md)
and its doubled reflection to obtain
$$
 (Y^{v^{-2}})^{-1}=X^{u^2} Z^{u^{-1}},\qquad Z=Y^{v^{-2}}Y^{vu}.
$$
Thus $Y^{v^{-2}},Y^v$ both centralize $H$, as $u$ normalizes $H$.
By ConjugationTests §2 all five translates do, including $Y$.
Since the $u$-translates of $Y$ generate a normal subgroup of index at
most five in $\langle Y,u\rangle$, they generate a subgroup containing
$H$. This makes $H$ abelian, a contradiction.

Finally, under the two laws, applying them also at $(u^2,v^2)$
gives hits $0,j$ and $0,-2j$ respectively. The
[split argument](Shift.md#2-specialization-to-the-ordinary-group)
gives an infinite $\langle Y,u\rangle$ in a section if $B$ is infinite.
This is excluded for all four shifts. The finite converse in the
same reference uses the class-six normal-closure bound.

## 3. Simultaneous avoidance with a length bound

Take $k\ge1$ infinite pairs $\langle y_i,s_i\rangle$ inside $D$ and
elements $x_i$ each giving a finite quotient upon killing it. There
is a **single** $g$ of signed length at most $64 k^2$ in $u,v$ for which
each $x_i^g$ commutes with at most one of the five $y_i^{s_i^j}$.
This bound is independent of the lengths of the inputs.

By §§1–2 it suffices to avoid $k$ left cosets of infinite-index subgroups.
Run the walk with holding probability $1/2$ and left multiplication by
each signed generator with probability $1/8$ each. On the left coset
space of any one such subgroup the transition matrix $P$ is symmetric,
positive semidefinite and contractive on $\ell^2$. The graph is connected
and infinite. Start at any vertex and let $f$ be the probability mass
after $n$ steps, $M=\max f$, $a_n=\|f\|_2^2\le M$. From a maximum there
is a simple path of length at most $\lfloor 2/M\rfloor$ ending at a
value at most $M/2$, since otherwise the mass along the path exceeds one.
Summing squared differences along it gives
$$
 a_n-a_{n+1}\ \ge\ \langle f,(1-P)f\rangle
 \ \ge\ \tfrac18 (M/2)^2/(2/M)\ \ge\ a_n^3/64 .
$$
Thus $a_{n+1}^{-2}\ge a_n^{-2}+1/32$. By symmetry and Cauchy–Schwarz
every transition probability at time $2n$ is at most
$(1+n/32)^{-1/2}$. At $n=32 k^2$ this is strictly less than $1/k$,
so the union bound suffices.

## 4. One conjugate missing five targets

For infinite $D$ and **any five** conjugates $y_j=Y^{b_j}$ in $D$ there
is a $g$ of signed length at most **25** with
$
                          [X^g,y_j]\ne1\quad(1\le j\le5).
$
Take $h=X$, $z=X^{S_1}$ and $H$ the finite residual of $\langle h,z\rangle$,
which is infinite by the same adjacent chain as in §2. Use six positions
$
                      h,\qquad z^{h^i}\quad(i\in\mathbb F_5).
$
Centralizing two of them forces centralization of $H$. For two indexed
positions this is FourTower (1). For $h$ and one indexed position they
generate the full pair.

Killing $Y$ makes $D$ finite by adjacency at $P_2,u^2$.
By §1 the set of $t$ with $[Y^t,H]=1$ is empty or lies in $aT$ with
$[D:T]$ infinite. In the nonempty case choose $t$ of length at most
five outside all $b_j^{-1}aT$. Indeed the ball of radius five in the
connected infinite left coset graph contains at least six vertices.
In the empty case take $t=1$. Now no $y_j^t$ centralizes $H$.
Each therefore commutes with at most one position, leaving a position
commuting with none. Conjugate back by $t^{-1}$. The conjugator has
length at most $|S_1|+2|h|+5\le4+16+5$.

## 5. A restriction from the unshifted commutations alone

Assume only at the given infinite pair that $[A_1,A_2]=1$ where
$A_i=\langle F(i),F(-i)\rangle$, as in [Four](Four.md). In particular
this applies to an infinite conjugate pair under the unshifted law.
Use the six positions of §4 and their counterparts with $X,S_1$
replaced by $Y,S_2$. Conjugate the first list by $u^l$ for any
$l\ne0\bmod 5$, leaving the second list unchanged.

**At most six of the 36 comparisons commute**, at most one in each
row and each column. Indeed each second-list entry $y$ belongs to $A_2$
and is a conjugate of $Y$. It centralizes $H$. For the set
$\{t:[y^t,H]=1\}$ in §1 take $a=1$.
In fact all powers of $S_1$ belong to the set. Indeed
$y$ commutes with $X,X^{S_1}$, so it centralizes the finite residual
of $\langle X,S_1\rangle$ by FourTower (1). That residual is normalized
by $S_1$ and contains $H$ by restriction of finite quotients.
Hence $T$ contains $S_1$ and cannot contain $u^{-l}$ since these
generate $D$. Thus $y^{u^{-l}}$ cannot centralize $H$. This proves
the column bound. Exchange the lists and reverse the shift for the
row bound, using $\langle S_2,u\rangle=D$.

More generally, any finite list of conjugates of $Y$ lying in $A_2$
has a **common** noncommuting partner in $H^{u^l}$. Each centralizer
there is proper by the preceding argument. It has infinite index by
perfection, since a finite coset action of a perfect exponent-five group
is trivial. A finite union cannot cover by the
[coset lemma](../burnside-positions/ConjugationTests.md#3-finite-colors-in-a-perfect-group).
This last argument gives no length bound for the partner.

## Replay

Run `python3 -B PerfectShifts.py` from this directory. The script checks
the three word identities in §2 by literal multiplication of conjugated
fifth powers in the free group. The structural arguments are on paper.
