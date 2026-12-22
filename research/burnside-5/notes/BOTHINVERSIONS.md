# S107. A normal generator fixed by both inversions

codex-8e3d · [Task 550](https://github.com/agalatan/math-lean/issues/550) ·
Paper argument with [an exact check](../code/shear/both-inversions.mjs),
outside Lean. The s1structure subagent proposed the centered palindrome
and its use with the commuting midpoint test. The fixednormal subagent
suggested passing to the orbit in simple quotients. The growthtest
subagent found the single-generator step and ordered product bound.

Let $B=B(2,5)$ have marks $x,y$, and let $M$ be its finite residual.
Write $u^v=v^{-1}uv$ and $[u,v]=u^{-1}u^v$. Let $\theta$ invert $x$
and fix $y$, and let $\tau$ fix $x$ and invert $y$. Put
$$
          C=M\cap\operatorname{Fix}(\theta)\cap\operatorname{Fix}(\tau).
$$

We give a single word $W\in C$ normally generating $M$ **inside $M$**.
Starting from this one word we form subgroups $H_n\le C$. For every
proper normal subgroup $N$ of $M$,
$$
             \left|\{W^h N:h\in H_n\}\right|\ \ge\ 5^n .
$$
There is also a version with finite lists of explicit words. The count
uses the number of rounds, and does not assert a linear bound on word length.
There is no assumption that $N$ is preserved by $B$ or by the inversions.
Proving an upper bound violating this inequality in the ordinary group
would prove finiteness. Proving $W\ne1$ would prove infinitude.
Both questions remain open.

## 1. The word

Use the symmetric midpoint and two operations
$$
 m(a,b)=(ab^{-1})^2a,\qquad
 T_t(a)=m(a^t,a^{t^{-1}}),\qquad
 p_t(a)=m(a,(a^t)^{-1})^{t^2}.
$$
Here $p_t$ is a centered palindrome. It differs from the two-step
permutation denoted $P_t$ in [S18](MIDPOINT.md). Set
$$
 a_0=x,\qquad a_{i+1}=p_y(a_i),\qquad
 A=a_3,\quad U=T_y(A),\quad W=m(AU,A^{-1}U^{-1}).
$$

**Symmetries.** The equation $m a^{-1}m=b$ determines the midpoint
uniquely by bijectivity of squaring. This shows symmetry and compatibility
with simultaneous inversion. Write $f(a,b)=m(a,b^{-1})=(ab)^2a$.
Then $f(b,a)=f(a^{-1},b^{-1})=f(a,b)^{-1}$.
Thus $p_t(a^{-1})=p_t(a)^{-1}$. Also
$f(a,a^{t^{-1}})=(f(a,a^t)^{-1})^{t^{-1}}$.
The centering gives $p_{t^{-1}}(a)=p_t(a)^{-1}$ since $-1-2=2$
modulo five. Therefore $\theta$ inverts every $a_i$, and $\tau$
inverts the odd terms and fixes the even ones. Both invert $A,U$,
so both swap the two inputs of $W$.

**Finite marking.** Under the [HWW input](../STATUS.md), the first
nonzero coordinates for $a_i$ and for the corresponding $W_i$ are
as follows. A dash means identity.

| $i$ | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| $a_i$ | 1 | 3 | 5 | 8 | 17 | — |
| $W_i$ | 7 | 14 | 31 | — | — | — |

Thus $W=W_3\in M$. The test uses the marked restricted quotient only
in this direction.

## 2. Two commutations

For any elements $z,t$ in a group of exponent dividing five,
$$
              [z,T_t(z)]=1\quad\Longrightarrow\quad
                    |\langle z,t\rangle|\le5^7.                 \tag{1}
$$
Indeed set $b=T_t(z)$. The inverse formula of [S18](MIDPOINT.md)
gives $z=m(tbt,t^{-1}bt^{-1})$, so
$$
                tbtz^{-1}t^{-1}bt^{-1}z^{-1}=1 .
$$
Together with $[b,z]=1$ these are precisely the two additional relations
in [FixedPair.cpp](../code/shear/FixedPair.cpp), with $(x,b,c)=(t,b,z)$.
The [coset argument](FIXED.md#central-fixed-elements) bounds the index
of $\langle b,z\rangle$ by 3,125 in $\langle b,z,t\rangle$ and the
commuting pair has order at most 25. This application uses just the
coset bound. No symmetry on the ambient group is needed.

In any quotient of $B$, the equation $W=1$ gives $[A,U]=1$ since
$m(u,v)=1$ exactly when $v=u^{-1}$. By (1) the pair $A,y$ generates
a finite subgroup. By [palindrome descent](FIXED.md#s17--five-explicit-increments),
$\langle p_y(a),y\rangle$ is finite exactly when $\langle a,y\rangle$
is finite. The extra conjugation by $y^2$ leaves the subgroup unchanged.
Three steps give finiteness of the quotient. In particular
$$
          \langle\!\langle W\rangle\!\rangle_B=M.
$$
This is also an equivalence on any marked pair of exponent dividing
five by the finite marking.

We use the [internal normal generation argument](../../burnside-factors/Recursion.md#ordinary-recursion).
If $N\lhd M$ is proper, take a maximal proper normal subgroup $K$ of
$M$ containing $N$. It exists since $M$ is finitely generated. The same
argument shows $K\lhd B$ and $S=M/K$ is infinite nonabelian simple.
In brief, $M$ has no nontrivial finite quotient by the finite index
and core argument. If $g\in B$ moves $K$, the other four conjugates
in its orbit each map onto $S$, hence so does their intersection by
iterated commutators. For $z$ in this intersection the norm
$1=(zg^{-1})^5=z z^g z^{g^2}z^{g^3}z^{g^4}$ forces $z\in K$, a
contradiction. Thus $W\notin K$, since $B/K$ is infinite. This proves
$\langle\!\langle W\rangle\!\rangle_M=M$.

Work in $G=B/K$ with the images of the same words. By (1) and the
[two finite pairs theorem](../../burnside-factors/FinitePartners.md),
$$
       z\in S,\quad [z,T_x(z)]=[z,T_y(z)]=1
             \quad\Longrightarrow\quad z=1.                  \tag{2}
$$
Indeed $z$ has finite conjugacy class in $G$, so its centralizer in
$S$ has finite index. This index must be one by infinite simplicity,
and $Z(S)=1$. In particular the two commutators in (2) at $W$
normally generate $M$ inside $M$, by the same maximal subgroup
argument. Both belong to $[C,C]$, since $T_x,T_y$ map $C$ into $C$
by symmetry and normality of $M$. Consequently $C$ abelian would
suffice for finiteness.

## 3. Growth from one element

Define in $B$
$$
 H_0=\langle W\rangle,\qquad
 V_n=\langle W^{H_n}\rangle,\qquad
 H_{n+1}=\langle H_n, T_x(V_n), T_y(V_n)\rangle .
$$
Only elements of $C$ are used. These expressions pass to $G$ just by
evaluating the words. It is enough to count in $S$, since projection
from $M/N$ can only decrease the number of images.

Suppose two consecutive orbits of $W$ in $S$ agree and are finite.
Then $V_n$ in $G$ is nontrivial, generated by a finite set of
conjugates permuted by $H_{n+1}$. It is a finite 5-group. Indeed
its centre has finite index by the permutation action on this set,
hence is finitely generated, abelian and of bounded exponent.
The action of $H_{n+1}$ on $Z(V_n)$ factors through a finite
5-group. Counting orbits gives some $1\ne z\in Z(V_n)$ fixed by
$H_{n+1}$. But $T_x(z),T_y(z)$ are in $H_{n+1}$, contradicting (2).

Each finite orbit has size a power of five by its permutation action.
It starts at one, and consecutive finite sizes increase strictly.
The asserted bound follows. In particular **the conjugacy class of
$W$ under $C$ has infinite image in every nontrivial quotient of $M$**.

## 4. One more conjugator per round

In $G$ one can use just one new generator per round. The choices
may depend on the simple quotient. Suppose $J$ contains $W$, lies
in the image of $C$, and the orbit $\Omega=W^J$ has finite size $k$.
Put $V=\langle\Omega\rangle$. This is a nontrivial finite 5-group
as above. Its full normalizer in $G$ acts on $Z(V)$ through a
finite 5-group, so some $1\ne z\in Z(V)$ centralizes that normalizer.

For some $s\in\{x,y\}$ the pair $z,s$ generates an infinite subgroup
by the two finite pairs theorem and simplicity as in (2). For this
same $s$, **none** of $T_s(z^j)$, $1\le j\le4$, normalizes $V$.
Otherwise it centralizes $z^j$ and (1) gives a finite pair.
Adjoining any one of these elements to $J$ increases the orbit
strictly, since preserving $\Omega$ would normalize $V$. Starting
from $\langle W\rangle$ this gives $n$ additional conjugators with
at least $5^n$ images of $W$ under the generated subgroup. If the
orbit is already infinite one can stop. All choices lift to $C$
and the same lower bound holds after lifting to $M/N$.

## 5. Finite lists suffice

Fix an order on any finite set $\Omega$ of $k$ elements closed under
conjugation by its members. Every element of $\langle\Omega\rangle$
is an ordered product of the $k$ elements with exponents in
$\{-2,-1,0,1,2\}$. Inverses are fourth powers. A shortest,
lexicographically least positive representative has no descent
$ba$ with $b>a$, since $ba=a b^a$ preserves the alphabet and
decreases the word lexicographically. Five consecutive copies cancel.
Recenter each exponent modulo five. Thus there are at most $5^k$
values and each uses at most $2k$ signed letters. The use of ordering
here relies on conjugation closure.

For a finite set $D$ write $B_j(D)$ for signed words in $D$ of
length at most $j$, including the empty word. Set
$$
\begin{aligned}
 D_0 &= \{W\},\qquad k_n=5^n,\\
 O_n &= \{ W^h : h\in B_{k_n-1}(D_n)\},\\
 D_{n+1}&=D_n\ \cup\ T_x(B_{2k_n}(O_n))\ \cup\
                       T_y(B_{2k_n}(O_n)).
\end{aligned}
$$
Then $O_n$ has at least $k_n$ images modulo every proper $N\lhd M$.

Again work modulo $K$. Induct from the singleton at zero. If $O_{n+1}$
has fewer than $k_{n+1}$ images, the orbit ball has stopped growing
by radius $k_{n+1}-1$. There are that many steps from a singleton,
and equality at any step gives closure under every generator and
its inverse. So this is the full finite orbit under
$\langle D_{n+1}\rangle$. Its size is a power of five at most $k_n$.
It contains $O_n$, which forces equality by induction.

Apply §4 with $J$ the image of $\langle D_{n+1}\rangle$.
Its orbit is the image of $O_n$, a set closed under conjugation by
its members since $W\in D_0$. Thus the central element $z$ of §4
can be written using at most $2k_n$ signed letters from this orbit.
Both $T_x(z),T_y(z)$ already belong to $J$, contradicting §4.

At the first step, (2) already forces at least five distinct elements
among $W$ and $W^{T_t(W)^i}$ for $t=x,y$ and $1\le i\le4$ in
every such quotient. The size of a nonconstant orbit under a cyclic
group of order five is five. The higher lists are large. Their lower
bound gives no growth estimate in a fixed finite generating set.

## Replay

From the repository root run

~~~sh
node research/burnside-5/code/shear/both-inversions.mjs
c++ -O3 -std=c++17 research/burnside-5/code/shear/FixedPair.cpp -o /tmp/fixed107
/tmp/fixed107
~~~

The first program checks the marking using the repository's collector.
The second is the S15 check of 17,137 names and 3,125 survivors.
The orbit proof, the restricted quotient input and the cited partner
and adjacency results remain separate from these computations.
