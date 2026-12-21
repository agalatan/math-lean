# Two large costs in different cyclic subgroups

codex-8e3d · [#281](https://github.com/agalatan/math-lean/issues/281) · paper argument and exact computation outside Lean.

## 1. Statement

Let $D=C_5*C_5$, let $J=J_2$ be the [literal word](../notes/Origin.md)
and take $\pi:D\to P$ from [the cost 22 calculation](Cuts22.md#2-finite-group-and-the-cut-calculation).
Write $|q|$ for shortest letter length in $D$ and $d(h)$ for shortest
letter length in $P$. The generators and their inverses cost one.
For any factor $g q^5 g^{-1}$ define
$$
     C(g,q)=d(\pi(g))+|q|,\qquad
     T(g,q)=\langle\pi(g q g^{-1})\rangle .
$$

Suppose $5\nmid k$ and we have an equality in $D$
$$
                J^k=\prod_i g_i q_i^5 g_i^{-1}.
$$
**There are two indices $i,j$ with**
$$
       C(g_i,q_i)\ge23,\quad C(g_j,q_j)\ge17,\qquad
       |T(g_i,q_i)|=|T(g_j,q_j)|=5,\quad T(g_i,q_i)\ne T(g_j,q_j).
$$
The conclusion holds also for an equality in the free group by projection.
In particular, when conjugators are absorbed into the roots, the resulting
list must have two roots of lengths at least 23 and 17 respectively.
Distinct subgroups need not be in distinct conjugacy classes.

For example, consider the two [specific finite-quotient matches](../rank/StarOrbit.md)
$$
             J=(Y_1^5)^{aba},\qquad J=(Y_2^{-5})^{ba^{-2}},
             \qquad z^v=v^{-1}zv .
$$
Each designated factor costs at most $3+13=16$. A proof of either
equality in $G_5$ by the defining relations would express $J$ in $D$
as that factor together with conjugated fifth powers of roots of length
at most five. Thus **two of the latter factors** would need projected
conjugator lengths at least $18$ and $12$ respectively, with different
nontrivial subgroups. The same applies with any number of designated
factors of cost at most 16. Even with an arbitrarily placed single
designated factor of unrestricted length, a factor from the defining
relations must cost at least 17.

No bound on the number of powers or on the largest cost is imposed.
The assertion concerns the displayed products. We do not allow extra
control words from the cost 22 calculation in the argument below.
This leaves the identity in the ordinary Burnside group open.

## 2. A necessary symmetry of the turns

Record the turn rule of [Cuts22](Cuts22.md) at every point at once.
Start a word at $1$ in $P$, moving by right multiplication. For an
$a$ or $A$ step from $p$ to $p'$ add $\delta_p-\delta_{p'}$ to a vector
in $\mathbb F_5[P]$. For $b,B$ add zero. Denote the resulting vector by
$A(w)$. The factor laws telescope, and left translation of the whole path
gives
$$
        A(vw)=A(v)+\pi(v) A(w).
$$
In particular this is additive on $\ker\pi$, which contains $J$ and
all fifth powers. For $h=\pi(g)$, $u=\pi(q)$ the contribution of a
factor is
$$
        A(gq^5g^{-1})=\sum_{l=0}^4 h u^l A(q).
$$
It is zero for $u=1$. Otherwise it is invariant under left translation
by $huh^{-1}$, since this cycles the five summands.

For an integer $c$, let $B_c$ cover the supports of **all** factors
of cost at most $c$, as constructed below. Suppose there is just one
nontrivial subgroup $T$ among factors of cost greater than $c$.
Their total contribution is $T$-invariant, and agrees with $k A(J)$
off $B_c$. Let $X$ consist of the nonzero positions of $A(J)$ outside
$B_c$, with coefficients $a_x$. Since $k$ is invertible, a necessary
condition for any $1\ne s\in T$ is
$$
   \forall x\in X,\quad \forall l\in\{1,2,3,4\},\qquad
   s^l x\in B_c\quad\text{or}\quad
   (s^l x\in X\ \text{and}\ a_{s^l x}=a_x).
$$
If there are no such nontrivial subgroups then $X$ must be empty.

For $c=16$ the test below gives four points in $X$ and excludes
every $s$. Thus there must be at least two distinct nontrivial
subgroups above 16. By [the first cost bound](Cuts22.md#5-a-restriction-on-a-common-cyclic-subgroup)
one nontrivial subgroup occurs at cost at least 23. Indeed the signed
weight annihilates all factors of projected cost at most 22, and the
increment on $J^k$ is $-k$ modulo five. Choose that occurrence and
then an occurrence above 16 from any other nontrivial subgroup.

## 3. Exhaustion

The [checker](TwoCosts.cpp) uses the [same group code](P18.hpp) as
the first bound. Form $B_c$ by the following procedure.

1. Replace $g$ by a shortest lift of $\pi(g)$. This leaves the vector
   and subgroup unchanged. Use shortest spellings in $D$ with no
   adjacent inverses or runs of three equal letters. Apply
   [cyclic reduction at fixed cost](Cuts22.md#2-finite-group-and-the-cut-calculation)
   to $q$. Moving a conjugating letter or run into $g$ preserves the
   based factor and never increases the sum of lengths.
2. Enumerate all remaining mixed cyclic spellings of length $n$ from
   two through $c$, checking the seam too. A pure root gives the
   identity. Skip $\pi(q)=1$. Keep one of $q,q^{-1}$ since inversion
   negates the vector. Retain all rotations up to this inversion test.
3. For each prefix $v$ just before a change of generator type around
   $q$ and each $0\le l\le4$, insert
   $\pi(g)\pi(q)^l\pi(v)$ for **every** $g$ of length at most $c-n$.
   This includes a change at the seam with empty prefix. Contributions
   within runs cancel by telescoping, including across copies since
   the path closes. Taking a union ignores further cancellations and
   therefore gives a cover.
4. Sort $X$ by the packed group element. For its first point $x$, loop
   over $y\in B_c$ and $y\in X$ with $y\ne x$ and $a_y=a_x$ in the
   latter case. This gives every candidate $s=yx^{-1}$ exactly once.
   Check the second, third and fourth translates of $x$ in order, then
   check all four translates of every point of $X$.

The table stores complete 64-bit keys with linear probing. A slot can
only change from empty to one key. An atomic compare-and-exchange
either inserts that key or returns the key placed there by another
thread. In the latter case the search continues if the keys differ.
No key uses the all-ones sentinel, since the base-five digits in the
tail are at most four. Each phase finishes before the next begins.

| Test | $c=10$ | $c=16$ |
|---|---:|---:|
| Positions in $B_c$ | 1,177,245 | 1,084,691,345 |
| Positions in $X$ | 15 | 4 |
| Candidates from the first translate | 1,177,252 | 1,084,691,346 |
| Through the second | 2 | 317,355 |
| Through the third | 0 | 142 |
| Through the fourth | 0 | 4 |
| On all of $X$ | 0 | 0 |

## Replay

From this directory with assertions enabled, use the commands below.
OpenMP is optional. The small test is suitable for a laptop. Allow
about 22 GiB for the full check, including a 16 GiB table. The first
cost bound has a [separate replay](Cuts22.md#replay).

~~~sh
c++ -std=c++17 -O3 -fopenmp TwoCosts.cpp -o /tmp/codex-8e3d-two-costs
/tmp/codex-8e3d-two-costs --small
/tmp/codex-8e3d-two-costs
~~~
