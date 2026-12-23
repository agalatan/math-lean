# S151. One mixed fifth power for row 1 and a restriction on all 85 tests

codex-8e3d · [Deposit #705](https://github.com/agalatan/math-lean/issues/705) · [Task #697](https://github.com/agalatan/math-lean/issues/697) ·
Paper arguments and exact replays outside Lean. The threetest subagent
found the transfers and cross comparisons, row29 the palindrome and
its central subwords, shortnorm the test in §4.

We use $x^y=y^{-1}xy$ and $[x,y]=x^{-1}x^y$. In the ordinary free
Burnside group $B=B(2,5)$ use free generators $a,b$. The
[catalogue](../../burnside-infinity/shlepkin/Shlepkin-89.csv) has
89 rows. We use the [85 known criteria](../../burnside-factors/Catalogue.md)
with their existing finite inputs. The four others are 250, 251,
1859 and 1893. We leave all the ordinary identities open.

* §§1–2 transfer the first row to a commuting pair with one mixed
  fifth power. Any one of 25 comparisons detects finiteness.
* §3 turns row 29 into a reflection of eleven factors. Every odd
  central subword gives a separate finite-pair test.
* §§5–7 work in the partial model of [S150](EXCEPTIONALNORMS.md).
  Among the 85 criteria, **only row 29 is a single fifth power there**.
  Yet even for row 29 every proof after the short laws must use a root
  outside the conjugates of the adjacent subgroup through class eight.

## 1. Two free transfers

Use paired letters $x,y$. The signed first row $D$ is the product
of the first word below with the inverse of the second.

~~~text
xyyxxyxxxyxxyyx
yyyxyxyyyxyxyyy
~~~

Set
$$
 p=y^{-1}x,\quad q=xy^{-1},\quad T=[p,q],\quad w=yx^{-2},
 \quad U=x^{-1}y^2x^2,\quad S=T(x^2,y^2)^x,\quad h=y^{-2}xyx^{-2}.
$$
In $C_5*C_5$, with only $x^5=y^5=1$, we have
$$
 \boxed{[S,S^w]=U^5(D^{-1})^h},\qquad
 U=w^x w^{x^{-1}},\quad T=Uw^{-2},\quad S=w^{-1}U^{-2}.
$$
The [word checker](../code/shear/ShlepkinTransfer.py) removes 15
conjugates of pure fifth powers for the boxed identity and multiplies
them back in the free group. The one mixed root is $(y^2x)^x$.
On $x=a,y=a^b$ the word $y^2x$ reduces freely to `Baaba`.
Thus already in $G_5$, imposing all fifth powers of roots of signed
letter length at most five, this comparison is conjugate to $D^{-1}$.

There is also a transfer to $Z=[T,T^w]$. With capitals for inverses,
use $L=$ `yXXyxYYxyxYYxy` and $s=$ `xxyyXY`. In the same free product
$$
       Z^L=s(x^2y^{-1})^5s^{-1}\,D^{x^{-1}}\,(xy^{-2}xy)^5.
$$
This takes eight additional pure fifths, verified by free reduction.
With the same substitution the mixed roots become `aaBAb` and `aBAAbaBab`.
The latter fifth vanishes in the partial model $Q$ below. We do not
assume it vanishes in $G_5$. Shortening cyclically using pure powers
gives the two spellings for $D,Z$ of lengths 44 and 48 in the checker.
Inverting $b$ in the first gives the changed-marking catalogue word.

## 2. A five by five array in the ordinary group

In exponent five put $T_i=T^{w^i}$ and $S_i=S^{w^i}$, indices modulo
five. Multiplying the expressions of §1 using $w^5=U^5=1$ gives
$$
        S_i=(T_iT_{i-2})^{-1},\qquad T_i=S_{i-1}S_{i-2}.
$$
The two rows generate the same subgroup. Consider $[T_i,S_j]=1$.

* For $j-i=0,2$ this says two different $T$ positions commute.
  For $j-i=-1,-2$ it says two different $S$ positions commute.
  The [commuting row theorem](../Burnside5/Core/FibonacciOrbit.lean)
  with the corresponding nonzero stride makes the row abelian.
  Conversely an abelian row gives all 25 comparisons. Thus each
  of these twenty conditions is equivalent to $D=1$ on **any pair**,
  by §1. Each implies $\langle T,w\rangle$ finite since it is an
  extension of a finitely generated abelian group of exponent five
  by a cyclic group of order dividing five.
* For $j-i=1$ the condition reads $[T_i,T_{i+1}T_{i-1}]=1$.
  The [centered product theorem](../Burnside5/Core/CenteredProduct.lean)
  on $T_i,w^{-1}$ makes $\langle T,w\rangle$ finite here too.

For $x=a,y=a^b$, **each** condition implies $B$ finite. To see this,
write $F(r)=\{s:\langle r,s\rangle\text{ is finite}\}$, a
[subgroup](../../burnside-factors/PartnerSubgroup.md).
Inverting and exchanging $x,y$ is induced by the involution
$a\mapsto(a^b)^{-1}, b\mapsto b^{-1}$. It takes $T$ to $T^{-1}$
and $w$ to $w'=x^{-1}y^2$. Therefore $F(T)$ contains $w,w'$.
Since $T=w'(yx)^{-1}w^{-1}$ and $w^{-1}yx=x^3$, it contains $x,y$.
The [two-partner theorem](../../burnside-factors/FinitePartners.md)
places $T$ in the FC centre of $\langle x,y\rangle$, so its normal
closure there is finite. Modulo that closure, $p$ commutes with
$q=p^{y^{-1}}$. The [adjacent pair theorem](../Burnside5/Core/Single.lean)
makes $\langle p,y\rangle=\langle x,y\rangle$ finite in the quotient,
hence before quotienting. Apply adjacency again to $a,b$.

Conversely, if $B$ is finite, the adjacent subgroup has class at most
six by [FourTower §1](../../burnside-positions/FourTower.md#1-finite-groups-and-the-adjacent-pair).
In its lower central series $T\in\gamma_3$ since $p,q$ agree modulo
$\gamma_2$. Modulo $\gamma_4$ the two rows are constant with values
$T,T^{-2}$ respectively. Hence every cross commutator is in
$\gamma_7=1$. This argument for the free marking is separate from the
[arbitrary-pair descent](../../burnside-factors/Catalogue.md).

## 3. Row 29 and the central subwords

For the rest of the catalogue calculation use the **other sign**,
$x=a,y=bab^{-1}$, and write $H=\langle x,y\rangle$. Starting from
$(x,y)$ iterate $(r,s)\mapsto(rs,sr)$ three times to obtain
$c=xyyxyxxy,d=yxxyxyyx$. Then $W=cdc^{-1}d^{-1}$ is literally
row 29 in the changed marking, the [Thue–Morse word of length 54](../../burnside-frontier/notes/W54_MORSE_WITNESS_AND_ADIAN_AUTOMORPHISM_PEAK_FRONTIER.md).
At each step finiteness of the generated subgroup is preserved in
both directions by adjacency on $rs,r$. Thus killing $W$ forces
finiteness. The converse uses the existing finite check of depth five.

Write $h=dc^{-1}$, $f=b^{-1}h$ and let $\sigma$ invert $a$ and fix
$b$. The free identities are
$$
    W^{cb}=f\,\mathrm{rev}(f)^{-1},\qquad \mathrm{rev}(f)=\sigma(f).
$$
Here $\mathrm{rev}$ reverses letter order without changing signs.
The word $f$ is `aBaabaBabaaBabABAAbABAbAABA`. Put $t_i=a^iba^{-i}$.
In exponent five the eleven factors of $f$ have alternating signs
starting negative and indices
$$
                   1,\ 3,\ 4,\ 0,\ 2,\ 3,\ 2,\ 0,\ 4,\ 3,\ 1.
$$
The actual free heights in the middle are $5,7,8,7,5$. Thus the
reflection comparison replaces each index by its negative.

Write $P_n$ for the central $n$ factors with signs retained.
**Each column** gives a separate criterion for finiteness of $B$.
The test is that $P_n$ and the indicated $t_i$ generate a finite group.

| $n$ | 11 | 9 | 7 | 5 | 3 | 1 |
|---|---:|---:|---:|---:|---:|---:|
| $i$ | 0 | 1 | 3 | 4 | 0 | 2 |

For the proof, whenever a product $\ell$ of $P_n$ and $t_i^{\pm1}$
belongs to $H$, the test puts $t_i$ in $F(\ell)$. The shear
$b\mapsto ba$ fixes $H$ pointwise and takes $t_i$ to $t_i x$.
So $F(\ell)$ contains $x$ and $t_i x t_i^{-1}=x^i y x^{-i}$, hence
$x,y$. By the two-partner theorem $\ell\in\mathrm{FC}(H)$.
Work in $H/\mathrm{FC}(H)$, where $\sigma$ still acts. Finiteness of
this quotient suffices, since then the FC centre is finitely generated
and finite by bounded exponent, and adjacency applies.

* In fact $f$ partnering **any** $t_i$ suffices. Kill
  $t_i f=x^i y^{-i} h$. Then $h=y^i x^{-i}$. But
  $\sigma(h)=h^c=(h^{-1})^{x^i}$, using the reversed words $c,d$.
  Conjugation cannot invert a nonidentity element in exponent five.
  Thus $c=d$ and adjacency applies repeatedly. This also proves the
  nine-factor case since $f=t_1^{-1}P_9t_1^{-1}$.
* For seven factors put $s=xy^2x,t=yx^2y,h_2=ts^{-1}$.
  A cyclic shift of $t_3 P_7$ is $x^{-1}y h_2^{-1}$, by conjugation
  within $H$. Thus $z=x^{-1}y=h_2$. Applying $\sigma$ gives
  $(z^{-1})^{x^{-1}}=(z^{-1})^t$, so $[z,tx]=1$. But
  $tx=x z x^{-2} z x=z^{x^{-1}}z^x$. The centered product theorem
  on $z,x$ applies.
* For five factors $P_5t_4^{-1}=y^2 x y^{-1}x^{-2}y^{-1}x$.
  Setting this to one gives $yx^2y=xy^2x$, so $xy,yx$ commute.
* For three, $t_0 P_3=y^2xy^{-1}x^{-2}$ gives $y^2x=x^2y$.
  Put $r=yx^{-1}$ and $r_i=r^{x^{-i}}$. Then $r_i r_{i+1}=r_{i+2}$.
  The norm $\prod_{j=0}^4 r_{i+j}=1$ follows from $(r_i x)^5=x^5$.
  Pairing its first four entries gives $r_{i+2}r_{i+4}^2=1$.
  The row is cyclic and $\langle r,x\rangle$ finite.
* For one, $t_3,t_2$ are adjacent. The reverse implications are immediate.

## 4. A test beyond degree fourteen

For a separate criterion put $c=[a,b]$, $u=[c,a^{-1}]$, $v=[c,b]$,
$t=[u,v]$. The cyclically reduced word $[t,[t,u]]$ has length 88
and belongs to $\gamma_{15}$, so it vanishes even before imposing
short laws in the degree-14 model. Its vanishing in $B$ is equivalent
to finiteness. Indeed $[t,t^u]=1$ then gives finiteness of
$\langle t,u\rangle=\langle u,u^v\rangle$ and of $\langle u,v\rangle$
by adjacency. The shear $b\mapsto a^{-1}b$ fixes $c,u$ and takes
$v$ to $v u^b$. Hence $F(u)$ contains $u^b$, then $b$ by adjacency.
The shear gives $a^{-1}b$, hence $a\in F(u)$. Apply adjacency to
$a^{-1},c$ using $u=((a^{-1})^c)^{-1}a^{-1}$, and to $a,b$
using $c=a^{-1}a^b$. Conversely a finite $B$ has class at most 12.

## 5. Counting fifth powers after the short laws

Return to $x=a,y=bab^{-1}$ and $H=\langle x,y\rangle$.
Take exactly column `changed_generators_relator` of the catalogue.
For the [S150 model](EXCEPTIONALNORMS.md#2-models-and-finite-checks)
$Q$ of order $5^{56}$ use its degree filtration $D_i$, exponent
vector $\pi$, $K=Q^5$ and
$$
      C_8=Q/(KD_9),\qquad C_7=Q/D_8,\qquad M=(\ker\pi)^5.
$$
Here a subgroup superscript 5 denotes the subgroup generated by fifth
powers. **$Q$ is a quotient of $G_5$ and has elements of order 25.**
Both $C_8,C_7$ have exponent five. Write $\bar H$ for the image of
$H$ in whichever quotient is being used.

For each of the 85 criteria, any expression as a product of fifth
powers in $G_5$ must use some factor $r^5$ with all three properties

1. $r^5$ is nontrivial in $Q$,
2. $\pi(r)\ne0$,
3. the image of $r$ in $C_8$ belongs to **no conjugate** of $\bar H$.

This applies with repetitions and arbitrary placements, and in particular
to free proofs after discarding all short laws. The same restriction
holds if $C_8$ is replaced by $R$, which maps onto it. It is sharp in
$Q$ with respect to the indicated filtration. If we replace $C_8$ by
$C_7$, every row in $Q$ is a product using only roots mapping into
conjugates of $\bar H$.

Also the minimum number of fifth powers in $Q$ is as follows.

| Rows | Minimum | Number of rows |
|---|---:|---:|
| 29, 250, 251, 1859, 1893 | 1 | 5 |
| All others | 2 | 84 |

For the promised example let $L$ be the standard Lyndon bracketing
of [S150 §4](EXCEPTIONALNORMS.md#4-explicit-upper-bounds-inside-the-model).
For row 29 the following is an equality **in $Q$**.
$$
\begin{aligned}
 r={}&aL(abb)^2L(abbb)^3 L(aababb)^3 L(aabbab)^3 L(ababbb)^3 L(aabaabb),\\
 W={}&(r^{b^2})^5 .
\end{aligned}
$$
This does not certify the equality in $G_5$. Every row belongs to
the normal closure in $Q$ of the two fixed laws of S150 §4.

For 37 rows including row 1, the stronger **two distinct conjugacy
classes of cyclic subgroups** obstruction from S150 also applies,
with its class-seven exception. Their normal closures in $Q$ equal
one of the four normal closures of S150. If a row admitted a
certificate violating the obstruction, substitute that product in
an expression of the corresponding S150 target as a product of
conjugates of the row and its inverse. Neither conjugation nor inversion
changes the relevant class. This reasoning takes place in $Q$, where
the S150 lower bound was proved. The two extra spellings in §1 also
pass this normal-closure check. Their width in $Q$ is two by §1,
since the ninth-length root has trivial fifth there and the generator
inversion preserves the short laws.

## 6. Testing the adjacent subgroup

All linear calculations use the restricted Lyndon coordinates, logarithms
and weighted Newton grids of [S150 §5](EXCEPTIONALNORMS.md#5-exact-computation-and-replay).
The [checker](../code/shear/ShlepkinRoots.cpp) tests in $Q$ that the
only rows in $M$ are 250, 251, 1859, 1893. We show that
$$
                         (H K D_9)^5\le M .
$$
Here and below $H$ stands for its image in $Q$. This proves the
restriction in §5 by normality of $M$.

Put $z=x^{-1}y=[a,b^{-1}]\in D_2$. In $H$ use weights 1 and 2 for
$x,z$. Collect in those two letters through weight ten, since a
degree-eleven insertion into a fifth power is invisible. This can
be done in the free group before mapping, by ordinary Lyndon
commutator collection in the weighted lower central series.
Equivalently, collect through ordinary weight ten, discarding
commutators of weighted degree above ten. Reordering by weighted degree
is valid since interchanges introduce commutators of higher weight.
Exponents reduce modulo five since $x^5=z^5=1$ and every remaining
basic commutator belongs to $D_3$, of exponent five in this truncation.

For nonzero exponent vector normalize the $x$ exponent to one by
powering. This scales the log of the fifth power by a unit.
For the $H$ part take the grid of cost at most nine after the initial
$x$, charging weight minus one per insertion. For the zero-vector
case membership in $M$ is automatic. To test $H^5$ separately we
also use the grid after $z$, with cost at most four and weights
reduced by two. This gives $|H^5|=5$ in $Q$ and all 89 rows survive
modulo it. For $H D_9$ append ambient generators of weights nine
and ten on the right. Only one such insertion fits, leaving at most
one unit of cost. The replay tests every resulting fifth against $M$.

Finally $K\le D_8$ and $KD_9/D_9$ is generated by the fifth power $k$
of `AABBab` by S150. For $v\in H D_9$ the difference between
$(vk)^5$ and $v^5$ is the norm on $D_8$, a fourth difference.
It is additive in $k$ and depends on $v$ only modulo $D_4$ since
$8+4+1+1+1=15$. After normalization the 25 choices
$x z^i[x,z]^j$ cover this image. All 25 fifths after appending $k$
lie in $M$. This finishes the inclusion.

For the other direction the code spans the fifths of roots in
$H D_8$ by allowing insertions of cost seven as well. It also
takes conjugates of $(a u)^5$ for basis elements $u$ of weight eight.
The span contains every row. These powers lie in the abelian $D_8$,
so linear membership gives actual products in $Q$.

## 7. Deciding single fifths and verifying products

Every row $V$ is nontrivial in $Q$ and belongs to $D_{12}$.
For $V\notin M$ a fifth root must have nonzero exponent vector and
centralize $V$. Power the prospective root by $e=1,2,3,4$ as needed
to normalize its vector. Modulo $D_3$ it then has the form
$a b^j [a,b]^k$ or $b[a,b]^k$. On $D_{12}$ let $X,Y$ be conjugation
on the left by $a,b$ respectively minus the identity. All triple
differences vanish. The two centralizing tests are vanishing on $V$ of
$$
 X+jY+\tbinom j2 Y^2+jXY+k(XY-YX),\qquad Y+k(XY-YX).
$$
For 47 rows all fail. For the other 38 the sole possibility is
$a[a,b]^k=a^{b^k}\bmod D_3$ with one specific $k$ per row.

Conjugate on the left by $b^k$ and seek a root in $aD_3$ of the
corresponding conjugate of $V^e$. The 38 rows with all four scalars
give 60 distinct targets. Following the
[affine search](../../burnside-star/rank/PhaseModels.md), collect
the root after $a$ in restricted Lyndon order through weight ten,
skipping pivots of the imposed log relations. This skips no coset
because the leading coefficient of each pivot is one and later
coordinates are still free. Seven coordinates have weight three to
five. After fixing them, the log fifth is affine in the others,
since $6+6+1+1+1>14$. The code interpolates the constant on the
cost-nine grid and each linear coefficient on the grid of remaining
cost after its insertion. At all $5^7$ prefixes it tests the affine
system by elimination over $\mathbf F_5$.

Only row 29 hits. For this row the 12,500 matches among prefix and
target pairs have exactly the coordinates of $L(abb),L(abbb)$
fixed to $2,3$ respectively. All other five coordinates are free
at this stage, with all four target powers possible.

For upper bounds we reconstruct and multiply the actual powers in
$Q$. The four rows in $M$ use prefix $a$, and §5 gives row 29.
For the rest the variable suffixes are ordered products of basis
elements of weights six to ten. Ten rows use a fifth with prefix
$a L(abbb)$ followed by the inverse fifth of this prefix alone.
The remaining 74 use the two prefixes
$$
                  a^b,\qquad a L(abb)^j L(abbb)^{5-j}
$$
with $j=1,2,3$ for 47, 12, 15 rows respectively. Each reconstructed
product times the inverse target is checked against the short laws.

## Replay

From the repository root, with assertions enabled, run

~~~sh
python3 -B research/burnside-5/code/shear/ShlepkinTransfer.py
c++ -O3 -std=c++17 -Wall -Wextra -Werror -isystem research/burnside-star/code \
  research/burnside-5/code/shear/ShlepkinRoots.cpp -o /tmp/math-lean-codex-8e3d-shlepkin
/tmp/math-lean-codex-8e3d-shlepkin research/burnside-infinity/shlepkin/Shlepkin-89.csv
~~~

The C++ replay shares [the model code](../code/shear/ExceptionalModel.hpp)
with S150. No new Lean certification is claimed. The next test is
whether any fifth root with the row 29 prefix restriction works in
$G_5$. Failure for all such roots would still leave arbitrary products
in the ordinary problem open.
