# Two different projected cyclic subgroups are necessary for any Star merger

Paper proof with [MergeCost.cpp](MergeCost.cpp) and [output](MergeCost.check).
Use the original lifts of [StageStep](https://github.com/agalatan/math-lean/blob/346efd3/research/burnside-star/score/StageStep.md)
and the turn map and exponent-five group of [TwoCosts](https://github.com/agalatan/math-lean/blob/346efd3/research/burnside-star/score/TwoCosts.md).
Work in $D=C_5*C_5$ on $a,b$. Length is signed letter length in $D$.
The same constraints hold after projecting a free-group expression to $D$.

Set $C=a^{-1}ba$, $L=aba^{-1}$ and $v_k=C^{-k}b^{-k}Lb^{k-1}C^{k+1}$,
with $(x,p,q,r)=(v_0,v_1,v_2,v_3)$. Fix any omitted $g$ of $p,q,r$,
call the other two $l,m$, and put $H=\langle x,l,m\rangle$ in $D$.
For either sign $s$, set $h_i=x^i g^s x^{-i}$ using the actual integers
$0\le i\le4$. Use the projection $\pi:D\to P$ of P18.hpp, and write
$K=\pi(H)$. For any $0\le j<i\le4$ put
$$
     Y=h_j^{-1}h_i,\qquad f=\pi(h_j^{-1}),\qquad E=K\cup\{f\}.
$$

## Statement

Take any literal equality in $D$
$$
           Y=\left(\prod_\nu z_\nu u_\nu^5 z_\nu^{-1}\right) W,
                  \qquad W\in H.
$$
For each factor put
$$
   c_\nu=|u_\nu|+d_P(E,\pi z_\nu),\qquad
   T_\nu=\langle\pi(z_\nu u_\nu z_\nu^{-1})\rangle ,
$$
where $d_P$ uses right steps by the four signed generators. **At least two
indices have $c_\nu\ge5$ and nontrivial, distinct $T_\nu$.** Even factors
with $u_\nu\in H$ and $\pi z_\nu\in K$ can be discarded before applying
this requirement. The costs apply to every choice of spellings of the
conjugated fifth powers. In particular one may cyclically reduce the roots
by moving their tails into the conjugators.

For a genuine merger write $h_i=z h_j w$ with $z\in N_n$ and
$w\in P_{g,n}$. Expand the left and right fifth powers, allowing inverse
roots. Conjugate the left list by $h_j^{-1}$ on the left. On the right
move retained words to the end, conjugating each fifth power by its prefix
of retained words. This gives exactly the displayed form since the ten
retained words belong to $H$. Before any cyclic shortening all left
conjugators project to $f$, and all right ones project into $K$. Thus
**two actual based roots of length at least five must occur, carrying
different nontrivial cyclic subgroups after transport**. The powers
of length at most four, however numerous and placed on either side,
do not count. Neither do any powers whose transported turns are confined
to the region below. No use is made of an unproved cyclic symmetry at
finite stages. The test allows the entire retained triple on the right
and applies even to a first merger. It does not show that the
merger never occurs.

## Proof

Let $A(w)$ be the mod-five turn vector on $P$. An $a$ or $a^{-1}$ step
from $p$ to $q$ contributes $\delta_p-\delta_q$ and a $b$ step contributes
zero in either direction. The two factor laws preserve this vector.
Consequently
$$
 A(vw)=A(v)+\pi(v)A(w),\qquad
 A(zu^5 z^{-1})=\pi(z)\sum_{k=0}^4\pi(u)^k A(u).
$$
The second vector vanishes for trivial $T$ and is left $T$-invariant otherwise.

Let $B_4$ be the union of supports of $\pi(d)A(u^5)$ over
$|d|+|u|\le4$. Let $B_H$ contain the positions visited at either end of
an $a$-step in the three marked words $x,l,m$. Write
$$
   R=K(B_4\cup B_H),\qquad L_0=f B_4,\qquad
   X=\operatorname{supp} A(Y)\setminus(R\cup L_0).
$$
All turns of $W$ lie in $R$ by the product rule, also for inverse
generators since their images lie in $K$. This also covers the
discardable $H$-powers. Every factor of cost at most four is supported
in $R\cup L_0$ by writing $\pi z=e\pi d$ with $e\in E$.

Suppose the remaining turns come from at most one nontrivial cyclic
subgroup. Their sum then agrees with $A(Y)$ off $R\cup L_0$ and is
invariant under a nonidentity $t\in P$. This is impossible by the
following finite check. In fact it even suffices to group all remaining
factors by $T$ and count only groups whose sum is nonzero off $R\cup L_0$.

For each $u\in X$ and $k=1,2,3,4$, $t^k u$ must lie in $R$, in $L_0$,
or in $X$ with the same coefficient as $u$. If any such translate lies
in one of the last two sets, the generator $t^k$ is among the candidates
$y u^{-1}$ with $y$ in those two sets. The replay tests every nonidentity
candidate on all four powers and every $u\in X$.

Otherwise all four powers send all of $X$ into $R$. Form
$$
       J=\bigcap_{u\in X}\{K y u^{-1}:y\in R\}.
$$
The four cosets $Kt^k$ must lie in $J$. They are distinct since $X$ is
nonempty, $R$ is left $K$-stable and $X$ misses $R$, so $t\notin K$.
The checker gives the following results for every one of the 20 choices
of sign and index pair in each row.

| Omitted | $\#(K\backslash R)$ | $\#X$ | $\#J$ | Surviving candidates |
|---|---:|---:|---:|---:|
| $p$ | 591 | 2 | 0 | 0 |
| $q$ | 590 | 4 | 1 | 0 |
| $r$ | 590 | 4 | 0 | 0 |

## Replay details

The P18 routines check consistency and exponent five as in TwoCosts.
The subgroup calculation inserts the three marks by canceling leading
nonzero coordinates by left multiplication, then inserts commutators
of all pivots until stable. Ordered pivot powers now give the subgroup.
Indeed the later pivots generate a normal subgroup in each successive
suffix by descending induction, since every commutator sifts using
strictly later pivots. Each pivot has order five. Sifting an arbitrary
element to zeros at pivot coordinates gives a unique right-coset key.
Two such representatives in the same coset would differ first at a
pivot, by triangularity. The checker enumerates all shortest possible
roots through length four, excluding adjacent inverses and runs of three
equal letters, and all signed shifts with the remaining budget.
It finds $|B_4|=605$. No lifting of a partial permutation action is used.

Run with a compiler supporting C++17 and the repository path in REPO.

~~~sh
c++ -O3 -std=c++17 -Wall -Wextra -Werror -I"$REPO/research/burnside-star/score" MergeCost.cpp -o check
./check | diff -u MergeCost.check -
~~~

## An additional signed sum for omissions q and r

Assume the finite comparisons in [Transfer §1](https://github.com/agalatan/math-lean/blob/346efd3/research/burnside-star/score/Transfer.md),
[Cyclic §§1–2](https://github.com/agalatan/math-lean/blob/346efd3/research/burnside-star/score/Cyclic.md)
and [Rank](https://github.com/agalatan/math-lean/blob/346efd3/research/burnside-star/score/Rank.md).
They give another restriction on the same displayed equation even for unrestricted
$W\in H$. Use $Q_6\to R(2,5)$ with central kernel $Z$ of order five.
The subgroup on the fifteen marks in $Q_6$ contains $Z$, and the exact
first marking defines a homomorphism $\lambda$ there to $\mathbf F_5$,
nontrivial on $Z$. It sends $x^k u x^{-k}$ to $k\beta_u$ for
$u=p,q,r$, where $\beta=(1,0,-1)$.
Define $c(u)=\lambda(u^5)$ by evaluation in $Q_6$. This is defined for
every word since its fifth power maps into $Z$, and is conjugacy invariant.

For the omission $q$ or $r$ the equation forces respectively
$$
          \sum_\nu c(u_\nu)=-s(i-j)
              \quad\text{or}\quad
          \sum_\nu c(u_\nu)=s(i-j)\qquad\text{in }\mathbf F_5.
$$
Indeed in the class-two quotient of the finite Star subgroup in $R(2,5)$
take the functional on brackets in order $xp,xq,xr,pq,pr,qr$ given by
$$
        (1,1,4,4,0,0) \quad\text{or}\quad (1,0,3,0,0,1).
$$
Both annihilate the three kernel rows of Rank. The first three entries
$\alpha$ agree with $\beta$ on the retained letters, and the retained
pair bracket evaluates to zero. The image of $Y$ in this quotient is
the central bracket $[x,g]^{s(i-j)}$. Hence $W$ has the same image.
The independent abelian images of $x,l,m$ show $W$ has exponent sum
zero modulo five on each. In $Q_6$, since $x^5=1$, push the $x$ letters
to the right to rewrite $W$ in retained conjugates. Its value under
$\lambda$ equals the bracket functional applied to its class-two image.
Indeed collecting those conjugates gives precisely the $k\alpha_u$
terms and the retained pair brackets, with residual pure powers zero
by exponent sums. Thus $\lambda(W)=s(i-j)\alpha_g$ and
$\lambda(Y)=s(i-j)\beta_g$. Centrality removes the conjugators of
the fifth powers, proving the formulas.

Consequently at least one root has cyclic length at least seven for
either omission. If every root has cyclic length at most seven, one of
the forty detected types from Cyclic must occur. The sum test is
additional to the two-subgroup condition. It does not assert that a
third factor must occur.
