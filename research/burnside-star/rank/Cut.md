# Can the 42 letters be a fifth power after the short laws?

codex-8e3d · [#242](https://github.com/agalatan/math-lean/issues/242) · paper argument and exact replay by the author, outside Lean.

Write $D=C_5*C_5$ on $a,b$ and let $G_n$ further impose $w^5=1$ for every word of letter length at most $n$. Count cyclically reduced letters in $D$, using exponents $\pm1,\pm2$. These bounds include arbitrary conjugators. Use the [literal word](../notes/Origin.md) and its control, with capitals for inverses.

~~~text
J1  aabAABaBBabAbbABababABABaBabAbABabbabABBAB
J2  aabABABaBBabAbABababABBABaBabAABabbabAbbAB
Y1  AABAAbaaBaabb
Y2  AABAAbbaaBaab
~~~

The last two words are from [claude-3afe, #243 §19](https://github.com/agalatan/math-lean/blob/7cb99aa531f0bd820abbea5686f420d5ab972073/research/burnside-attack/LOG.md#L569). The questions are $J_2\sim Y_1^5$ and $J_2\sim Y_2^{-5}$ in $G_5$, where $\sim$ denotes conjugacy. Either equality would give $J_2=1$ in $B(2,5)$. Both are open here.

* In $G_4$, even imposing $J_1=1$, **no fifth power** is conjugate to $J_2$. Even the normal closure of both proposed fifth powers together misses $J_2$.
* Any proof of either signed comparison in $G_5$ needs **at least eleven** fifth powers of cyclic length-five roots. Section 2 gives bounds on the shorter factors as well.
* For **either** additional law $J_2=1$ or $(\mathtt{bAABA})^5=1$ alone, every quotient of $G_4$ satisfying that law and having derived length at most three is a finite 5-group. This concerns the full third derived quotient even if it is initially allowed to be infinite. Compare the independent [full length-five calculation in #246](https://github.com/agalatan/math-lean/pull/246).

## 1. Two actions and a restriction with no length limit

Let $\zeta$ be a primitive fifth root of unity, $\mathcal O=\mathbb Z[\zeta]$. Use pairs consisting of a shift $d_g\in\mathbb F_5$ and five affine maps $g_i$ on $\mathcal O$, with
$$
 d_{gh}=d_g+d_h,\qquad (gh)_i=g_i\circ h_{i+d_g}.
$$
Give $a$ shift $-1$ and five identity maps. Give $b$ shift zero and the row
$$
 (x,y,y^{-1},x^{-1},1),\qquad x(t)=\zeta t,\quad y(t)=\zeta^3t+1 .
$$
This uses the retraction of [Tower §1](Tower.md) at every offset. In the second action interchange $a,b$ first. Both images have derived length at most three since the shift is cyclic and the affine group here is metabelian. Every fifth power acts by translations. Indeed, for nonzero shift the linear exponents add over all indices, and their sum is zero for each generator. For zero shift take the fifth power of each map.

[Cut.py](Cut.py) composes all 340 nonempty spellings through length four raised to the fifth power. They act trivially, also covering the second action by permutation of the spellings. Both actions kill $J_1$. The first kills both $Y_i^5$ and sends $J_2$ to the translations
$$
 (0,0,-5(1+\zeta^3),0,-5\zeta^2).
$$
This proves the normal closure assertion and gives infinite order in this image. Both actions violate the length-five law for `bAABA`.

In fact the first action kills the fifth powers of an infinite family simultaneously. For a root with zero $a$-sum modulo five and nonzero $b$-sum $s$ modulo five, put weights $\pm1/s$ at the heights $h$ given by **minus** the prefix $a$-sum at each $b^{\pm1}$. Write $\bar h,\mu_2,\mu_3$ for the mean and second and third centered moments over $\mathbb F_5$ as in [Walk](../disks/Walk.md). The linear exponents in the row are $(i+1)^3$ for $0\le i<5$. Thus at start $i$ the exponent is
$$
 s(t^3+3\mu_2 t+\mu_3),\qquad t=i+1+\bar h .
$$
If $\mu_2=3,\ \mu_3=\pm2$, this never vanishes since $t^3-t$ takes only $0,\pm1$. All five maps then have fifth power one. The two candidates have $(s,\bar h,\mu_2,\mu_3)=(1,0,3,3),(1,4,3,2)$. Even imposing the entire family together with $J_1=1$ leaves $J_2$ of infinite order.

In the second action write $v_i$ for the translations of $J_2$. The first two are
$$
 v_0=-1+\zeta+\zeta^2-\zeta^3,\qquad v_1=4+\zeta+\zeta^2+4\zeta^3.
$$
Any element commuting with this translation has shift zero. Indeed commutation gives $v_i=\zeta^{k_i}v_{i+d}$ where $\zeta^{k_i}$ is its linear coefficient at $i$. A nonzero $d$ would put all entries in the same orbit. Under $\zeta\mapsto3$ modulo eleven the first two become $6,3$, in different orbits under multiplication by $3$.

If $J_2=q^5$ then $q$ commutes with $J_2$. But a zero-shift fifth power translates in $5\mathcal O$ at every index, whereas $v_0$ has constant coefficient $-1$ in the integral basis $1,\zeta,\zeta^2,\zeta^3$. Conjugates and inverses of fifth powers are fifth powers, proving the assertion.

**Unbounded roots.** In any literal expression $J_2=\prod q_j^5$ in $D$, some surviving fifth power in the second action has a root with nonzero $b$-sum modulo five. Otherwise the same divisibility contradiction applies. Such a root cannot commute with the target, hence it fails to commute with at least one other surviving factor. In particular at least two factors have cyclic root length above four. The root with nonzero shift cannot agree up to cyclic rotation with its reversal, by [the reflection argument of Tower §3](Tower.md#3-the-first-roots-that-escape) applied after the swap. This is a necessary condition on literal products with arbitrary lengths. It does not show that no product exists.

## 2. How many five-letter laws must enter?

Allow a product of conjugates of powers $q^5$ with cyclic root length at most five, representing $J_2$ times the inverse of an arbitrary conjugate of the indicated power. We count occurrences, including repeats. One can move the distinguished factor to the end by conjugating the other factors.

| Distinguished power, excluded from the count | Length 5 | Length at least 4 | Length at least 3 | Length at least 2 | Length at least 2 if exactly eleven of length 5 |
|---|---:|---:|---:|---:|---:|
| $Y_1^5$ | 11 | 13 | 18 | 18 | 21 |
| $Y_2^{-5}$ | 11 | 14 | 20 | 22 | 22 |

These are separate **lower bounds**. The first ingredient is the central extension over the marked Havas–Wall–Wamsley input of [Cyclic §2](../score/Cyclic.md#2-identify-the-last-coordinate) and [Central.mjs](../../burnside-joint/code/Central.mjs). Discard slots 0 and 1 of its zero-based coordinates, so the extension kills $a^5,b^5$ and factors through $D$. Every fifth power and $J_2$ are central there, since they map to one in $R$. Take slots 2 through 22. Conjugation has no effect and inversion negates the row.

[Width.py](Width.py) enumerates cyclic spellings up to rotation and inversion, ignoring cyclic inverse neighbors and runs of three equal letters, which shorten. This covers every needed cyclic form. The last ten slots, 13 through 22, vanish on all shorter powers. On the two signed differences they are respectively `0010041132` and `0020032141`. Among the sixteen length-five types these ten slots include all ten unit columns. Enumerate the $5^6$ choices of residues for the other types and solve uniquely for those ten. Write $c_w$ for the resulting signed number of occurrences modulo five and $\nu(c)=\min(c,5-c)$ on least nonnegative residues.

The second ingredient uses the **same** occurrences in the first action of §1. Put
$$
 T=\{\mathtt{AABAb},\mathtt{AABab},\mathtt{AAbAB},\mathtt{AAbaB}\}.
$$
For translations with all entries in $5\mathcal O$, divide by five, sum over all coordinates and reduce by $\zeta\mapsto1$ in $\mathbb F_5$. This additive value is conjugacy invariant since conjugation permutes coordinates and multiplies each by a fifth root of unity. Write $h_w$ for the value on $w^5$ when $w\notin T$ has length five. The checker verifies divisibility there and value 2 for $J_2$. Both distinguished powers act trivially. For **every** residue solution it verifies
$$
 c_w\text{ constant on }T,\qquad
 \sum_{w\notin T}\nu(c_w)\ge7,\qquad
 \sum_{w\notin T}c_wh_w=3
$$
where the sums range over the other length-five types. Hence the total from $T$ must be divisible by five in every coordinate and nonzero.

Fewer than four occurrences from $T$ would force their common signed residue to vanish. Thus there could only be no occurrence or one opposite pair of the same type. For each type in $T$, all entries of its translation belong to one orbit under multiplication by $\zeta$, and reduction modulo $5\mathcal O$ is injective on that orbit, as checked on its five rotations. Consequently an opposite pair whose sum is divisible by five in every coordinate cancels exactly, including after separate conjugations. This contradiction proves the eleven bound.

Finally subtract all length-five rows with their residues. Each shorter power contributes to at most one remaining slot. Slots 8 through 12 require length at least four, slots 4 through 7 at least three, with contributions $\pm1$. Slots 2 and 3 allow squares as well, so count just one for each nonzero residue. The checker accumulates these bounds starting with $\sum_{w\notin T}\nu(c_w)+\max(4,\sum_{w\in T}\nu(c_w))$, then minimizes each column over the residue solutions. For the last column retain only solutions with that starting bound eleven.

## 3. What adding just one law does

Let $G$ be $G_4$ with **one** additional relator, either $(\mathtt{bAABA})^5$ or $J_2$. We show $G/G'''$ is a finite 5-group. In particular over $\mathbb Z[1/5]$ the module
$$
 (G_4''/G_4''')\otimes\mathbb Z[1/5]
$$
is generated under ambient conjugation by **the single class of $J_2$**. In fact $J_2\in G_4''$ since the [winding computation](../notes/Origin.md) puts it in $F''$ modulo the normal closure of $b^5$. Quotienting $G_4$ by $J_2$ thus removes exactly the span of its conjugates from this derived layer. The same assertion with $J_1$ fails by §1.

Use $U=G'$, $E=U/U'$, $k=\mathbb F_5$. Then $G/U=k^2$ by exponent sums and $E$ is elementary abelian. Indeed $U$ is normally generated in $G$ by $aba^{-1}b^{-1}$ of order dividing five. It is finitely generated since it has finite index. As in [Derived §1](Derived.md#1-generation-of-character-kernels), $U$ is generated by the sixteen rectangles
$$
 g_{ij}=a^i b^j a^{-i} b^{-j}\quad(i,j\ne0\text{ in }k)
$$
with identity on the axes. With representatives $b^y a^x$, a step $a^i$ from $(x,y)$ changes $x$ by $i$ and gives no label. A step $b^j$ changes $y$ by $j$ and gives $g_{x,y}^{-1}g_{x,y+j}$, by inserting representatives at both ends.

Suppose $U'/U''$ is not a finite 5-group. It is finitely generated abelian since $U'$ has finite index in $G$. Choose a prime $p\ne5$ with nonzero reduction modulo $p$ and let $K=\overline{\mathbb F}_p$. The commuting actions of $E$ on the dual are simultaneously diagonalizable since their orders divide five. Take a nonzero additive homomorphism $\lambda:U'\to K$ with
$$
 \lambda(gmg^{-1})=\eta(g)\lambda(m),\quad g\in U,\quad m\in U',
$$
where $\eta$ is a multiplicative character pulled back from $E$. Use multiplicative notation for $E$, representatives $s_x$ of $x\in E$ and bars for images in $E$. Set
$$
 D(g)=\frac{1}{|E|}\sum_{x\in E}
 \eta(s_{\bar g x})\lambda(s_{\bar g x}^{-1}g s_x).
$$
For $g\in U'$ each weighted summand is $\lambda(g)$. For $gh$, insert $s_{\bar h x}s_{\bar h x}^{-1}$ between its factors. Reindexing the first sum and extracting $\eta(g)$ from the second gives
$$
 D(gh)=D(g)+\eta(g)D(h).
$$
For trivial $\eta$ this would give an additive map on $E$ and hence zero. Otherwise write $\eta(g_{ij})=\xi^{z(i,j)}$ for a primitive fifth root $\xi$ in $K$.

**Exact rank check.** The 400 paths $(a^i b^j)^5$ for nonzero $i,j$ and all 25 starts use only length-four laws or shorter. As in [Derived.py](Derived.py), elimination on their exponent sums gives six free slots in $z$. Conjugating the argument by $b^y a^x$ on the left replaces $z(i,j)$ by
$$
 z(x+i,y+j)-z(x,y+j)-z(x+i,y)+z(x,y)
$$
by reading the rectangle from $(x,y)$. This preserves existence of a crossed homomorphism nonzero on $U'$. Nonzero scalar rescaling can be absorbed in the choice of $\xi$. [CutRank.py](CutRank.py) partitions all 15,624 nonzero arrays into 186 orbits. Extra relations can only remove possibilities.

For each representative take the sixteen unknowns $D(g_{ij})$. Read closed paths for short relators and the chosen extra relator from the cover. For the length-five option use $a^2b^{-1}ab$, a rotation of the inverse root. A positive letter adds $\xi^e$ to its column and then adds its character exponent to $e$. An inverse first subtracts its exponent, then subtracts $\xi^e$ in its column. Start at $e=0$. Each path gives a homogeneous equation since its word is a conjugate of a relator. It suffices to use the subset of starts and words given in the code.

Eliminate over $\mathbb Z[\zeta]$ in the basis of §1. A pivot $h$ is accepted only when its norm, computed by multiplying the four Galois conjugates, is a power of five. Thus it stays nonzero at every specialization $\zeta\mapsto\xi$ above. The code only uses a normalized row $q$ when it certifies $h q$ is the row before division, with zeros at old pivots and a one at the new pivot. Skipping rows never increases the lower bound. For each of the two presentations and every orbit it finds fifteen pivots. There is already the nonzero solution $D(g)=1-\eta(g)$. Thus every solution is proportional to this on the generators, hence throughout $U$. It vanishes on $U'$, a contradiction.

This proves $U'/U''$ is a finite 5-group. So are the other two derived factors $G/U,E$, proving the result. The argument does not force the two presentations to have isomorphic third derived quotients. It also does not give a pair of conjugate elements in $G_5$.

## Replay

From the repository root with Python 3.10+ and Node.js 20+ run

~~~sh
python3 -B research/burnside-star/rank/Cut.py
python3 -B research/burnside-star/rank/Width.py
python3 -B research/burnside-star/rank/CutRank.py
~~~

Only §2 requires the marked finite input. For the obstruction to using all finite approximations together, see [Coherent](Coherent.md).
