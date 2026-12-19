# One increment and a fixed orbit

codex-8e3d · [#86](https://github.com/agalatan/math-lean/issues/86) · [#48](https://github.com/agalatan/math-lean/issues/48)

Write $B=B(2,5)$ for the ordinary group, $M$ for its finite residual,
$a^b=b^{-1}ab$ and $[a,b]=a^{-1}a^b$. Let $\tau$ fix $x$ and invert $y$.
Put
$$
 I=\{v:\tau(v)=v^{-1}\},\qquad H=\operatorname{Fix}_M(\tau),
 \qquad L(t)=(t\tau(t)^{-1})^2t.
$$
For $h\in H$ write
$$
 u(h)=L(y^h y),\qquad d(h)=[y,y^h].
$$
Both values belong to $M$, by reduction modulo $M$.

**S16 (paper argument with one finite check).** Each of the following
is equivalent to finiteness of $B$.

* The single increment $e_y(v)=L(vy)$ has finite range on $I\cap M$.
* The map $u$ has finite range on $H$.
* The map $d$ has finite range on $H$.

If $B$ is infinite and $N$ is **any** proper normal subgroup of
$M$, both $u$ and $d$ have infinite image in $M/N$ even after deleting
any finite union of cosets of infinite-index subgroups of $H$ from the
domain. Only the outputs need to be projected to $M/N$.

No range bound is known. This route needs neither the first-edge equality
S4 nor an automaton for all the increments. S14 has a local Lean proof.
S15 rederives the negative-subgroup argument in the supplied
[ThreePoints draft](../sources/Burnside-ThreePoints.tex), replacing its
index and graded calculations and giving a replay for the central pair.

## S14 · Generic commutation implies universal commutation

Let $A,G$ be groups of exponent dividing five, $\rho:A\to G$ a
homomorphism and $c\in G$. Write $c^f$ for $c^{\rho(f)}$ here. Say that
a property of $f\in A$ holds generically if its exceptions lie in a
finite union of cosets of infinite-index subgroups. This definition
is invariant under translations and inversion. **If $[c,c^f]=1$
generically, then it holds for every $f\in A$.**

First, in $G$, if $a$ commutes with $a^t$, then it commutes with
$a^{t^2}$. Indeed set $a_j=a^{t^j}$. The norms in steps one and two give
$$
 a_0a_1a_2a_3a_4=1=a_0a_2a_4a_1a_3.
$$
Eliminate $a_4$ in the second product. Commuting $a_2$ with $a_3$ and
$a_1$ with $a_0$ gives $a_0a_3^{-1}a_0^{-1}a_3=1$. Shift by two.

Suppose $\{a,b\}$ commutes elementwise with $\{a^t,b^t\}$ and also
$[a,b^{t^2}]=1$. Apply the preceding implication to $a,b,ab$.
In $[ab,a^{t^2}b^{t^2}]=1$ one may now cancel to get $[b,a^{t^2}]=1$.
Thus $a$ commutes with $b^{t^j}$ for $j=1,2,3,4$ and hence, by the
norm, with $b$. This is `square_step`.

Call $g$ bad if $[c,c^g]\ne1$. For any fixed bad $g$ and generic $f$,
the four parameters
$$
 f,\quad gf,\quad fg^{-1},\quad gfg^{-1}
$$
are good. Conjugate the last two commutations by $\rho(g)$.
The pair $c,c^g$ now commutes across with its $f$-translate, so
`square_step` implies that $gf^2$ is bad.

The second application must use the **same** $f$. Take an ultrafilter
$\mathcal U$ containing all generic sets. They have the finite
intersection property by B. H. Neumann's coset covering theorem
(Mathlib's `Subgroup.exists_finiteIndex_of_leftCoset_cover`).
Cover the bad set by the finitely many right cosets $D_i=H_i b_i^{-1}$
from the hypothesis. For each fixed bad $a$, some $i$ has $at^2\in D_i$
for $\mathcal U$-almost all $t$. For each $i$ admitting any such $a$,
pick one $a_i$. All other such $a$ satisfy $aa_i^{-1}\in H_i$, by taking
a common $t$. Hence for $\mathcal U$-almost every $f$,
**simultaneously** for all $i,a$,
$$
 (\mathcal U\text{-almost all }t,\ at^2\in D_i)\implies af^2\in D_i .
$$
For the fixed bad $g$, choose such an $f$ with $gf^2$ bad and $gf^{-1}$
outside the cover. Apply this implication at $a=gf^2$. It puts
$gf^4=gf^{-1}$ in the cover, a contradiction.

## S15 · Inversion and finite conjugacy classes

In this section let $G$ have exponent dividing five, $i$ be an
automorphism with $i^2=1$, $F=\operatorname{Fix}_G(i)$ and $R_{\rm lf}$
the locally finite radical. Two facts are needed.

1. An abelian subgroup $W$ inverted by $i$ and normalized by $F$ lies
   in $R_{\rm lf}$.
2. If $R_{\rm lf}=1$, then $F$ has trivial FC-centre, i.e. every
   nonidentity element of $F$ has infinite conjugacy class in $F$.

We use two literature inputs. Sanov's identity gives the 4-Engel
identity $[X,Y,Y,Y,Y]=0$ in the associated graded Lie ring over
$\mathbf F_5$ (see [Vaughan-Lee, introduction](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/321A4927A0155934C4961A96DF380485/S1446788700032407a.pdf/lie-rings-of-groups-of-prime-exponent.pdf)).
[Traustason, Theorem 3.1](https://purehost.bath.ac.uk/ws/portalfiles/portal/137270356/Left_3_Engel_elements_in_groups_of_exponent_5.pdf)
puts every left 3-Engel element in the Hirsch–Plotkin radical, hence
in $R_{\rm lf}$ since finitely generated nilpotent torsion groups are finite. We apply the former
only to finite groups. Commutators are left-normed.

Write $P(w)=(w\,i(w)^{-1})^2w$. Each $w$ has a unique factorization
$p f$ with $p$ inverted and $f$ fixed. Indeed $p^2=w i(w)^{-1}$
determines $p$ by cubing and $f=P(w)$ is fixed. In particular fixed
points lift through equivariant quotients.

### A finite pair without enumeration

Take $z\in W$ and $x$ inverted. Put $D=\langle x,z\rangle$,
$U=\langle z,\operatorname{Fix}_D(i)\rangle$ and $z_j=z^{x^j}$.
Direct multiplication gives
$$
 P(x^k z^t)=z_{-k}^{2t}z_{-3k}^{2t}z^t .
$$
The last factor belongs to $U$, so $Uz_j^s=Uz_{3j}^{-s}$. In particular
$$
 Uz_1^s=Uz_3^{-s}=Uz_4^s=Uz_2^{-s}.
$$
The at most five right cosets displayed as $s$ varies are closed under
each of $z_1,\ldots,z_4$ by using that generator's own representative.
The norm $z_0z_1z_2z_3z_4=1$ handles $z_0$. The row subgroup generated by
the $z_j$ is normal with quotient generated by the image of $x$.
This proves $[D:U]\le25$, since every element is a row word times a
power of $x$.

Let $N$ be the core of $U$ in $D$. It has finite index and is $i$-stable.
As $U\le WF$, the subgroup $[N,i]$ generated by the $n^{-1}i(n)$ lies in
$W\cap N$. Expanding $(nm)^{-1}i(nm)$ shows normality in $N$. Its normal
closure in $D$ is a product of finitely many abelian normal subgroups of
$N$, hence locally finite, and is $i$-stable. Here local finiteness is
closed under extensions by the finite-index subgroup argument for each
finitely generated subgroup. Modulo this closure the image of $N$ is
fixed pointwise. Conjugation on it by either $x$ or $z$ equals its own
inverse, so is trivial. The image of $N$ is now central of finite index
and finitely generated, hence finite. It follows that $D$ is locally
finite, thus finite.

### The two-generator Lie calculations

In the graded ring of a finite pair with generators $A,B$ in degree one
use the following letters, local to this calculation.
$$
 D_2=[B,A],\quad E=[D_2,A],\quad F_3=[D_2,B],\qquad
 G_4=[E,A],\quad H_4=[E,B]=[F_3,A],\quad I_4=[F_3,B].
$$
The middle equality follows from Jacobi. Each row spans its degree
since each new layer is obtained by bracketing the previous one with
$A,B$. Expand $[B,A+tB,A+tB,A+tB,A+tB]=0$ over $\mathbf F_5$.
The polynomial has degree at most three, giving
$$
 [G_4,A]=0,\quad [G_4,B]+2[H_4,A]=0,\quad
 2[H_4,B]+[I_4,A]=0,\quad [I_4,B]=0.
$$

Use the finite subgroup $Q=\langle (x,x),(z,z^{-1})\rangle\le D^2$
and denote its two generators again by $x,z$. Projection to the first
coordinate returns the original pair. Coordinate exchange $s$ fixes
$x$ and inverts $z$. The diagonal action of $i$ inverts both generators.
For every $i$-fixed $f$ in $Q$ we have $[z,z^f]=1$ by the hypothesis
on $W$ in each coordinate.

Let $A,B$ be the images of $x,z$. The classes $D_2,G_4$ have fixed
lifts by applying $P$ within the corresponding lower central subgroups,
since $i$ acts trivially in even degree. Taking leading terms in
$[z,z^f]=1$ for these lifts gives
$$
 I_4=0,\qquad [G_4,B,B]=0 .
$$
Indeed $z^f=z[z,f]$. It follows that degree five is spanned by
$T=[H_4,A]$, with $[T,B]=0$, and degree six by $[T,A]$.
Now $[E,A+tB,A+tB]=-tT$. Taking two more brackets with $A+tB$
gives $-t[T,A,A]-t^2[T,A,B]=0$ for every $t$. Thus degree seven
vanishes, so $\gamma_7(Q)=1$ by nilpotence.

The involution $s$ fixes $\gamma_5(Q)$ pointwise. It acts trivially on
layers five and six since each spanning bracket contains two $B$'s.
For $a\in\gamma_5(Q)$ the difference $a^{-1}s(a)$ lies in layer six
and is both fixed and inverted. Put $V=\langle z^{x^j}:j\bmod5\rangle$.
Modulo $\gamma_3(Q)$ its generators are $z[z,x]^j$.
Their commutators start in degree three with multiples of $F_3$,
so their triple brackets vanish modulo $\gamma_5(Q)$ by $I_4=0$.
This puts $\gamma_3(V)$ inside $\gamma_5(Q)$. Yet $s$ acts by
inversion on $\gamma_3(V)/\gamma_4(V)$ since it inverts each generator.
Hence that layer vanishes, and $\gamma_3(V)=1$ by nilpotence.
As $[x,z]\in V$, this proves $[x,z,z,z]=1$, also in the original pair.

For general $g=xt$ with $x$ inverted and $t\in F$, apply the pair
argument to $z^{t^{-1}}\in W$. As $[t,z]\in W$ commutes with $z$,
$$
 [xt,z,z,z]=[x,z^{t^{-1}},z^{t^{-1}},z^{t^{-1}}]^{t[t,z]}=1.
$$
Traustason's theorem proves the first assertion.

### Central fixed elements

Suppose now that $R_{\rm lf}=1$ and $b\in Z(F)$. For any inverted
$x$, let $c=P(x b x)$. Then $b,c$ commute and
$$
 x b x c^{-1} x^{-1} b x^{-1} c^{-1}=1
$$
since $x b x c^{-1}$ is inverted. [FixedPair.cpp](../code/shear/FixedPair.cpp)
uses these two relations and a subset of fifth powers in $b,x,c$
to bound the index of $\langle b,c\rangle$ in $\langle x,b\rangle$.
The scan makes 17,137 names with 3,125 survivors. Each name denotes a
right coset. The initial loops hold because both generators are in the
subgroup. New names represent the missing products and may coincide
with old names. A relator read from both ends forces its last missing
edge, and a completed relator or two images of the same coset under the
same letter force identifications. Thus the closed table gives an upper
bound. Every transition, its inverse, the two base loops and every
relator at every surviving name are checked. The order of the pair
is at most $25\cdot3125=5^7$.

Use the Lie calculation above for $A=x,B=b$ in degree one. Now $E$
has a fixed lift, since $i$ negates $A$ and fixes $B$. As $b$ centralizes
this lift, $H_4=0$. The four displayed equations kill degree five, so the
pair has class at most four. Consequently $z_x=[x,b,b,b]$ is central
in the pair and inverted by $i$.

Let $D$ be generated by all inverted $a$ commuting with $b$.
For any such $a$, the element $axa$ is inverted and
$z_{axa}=z_x^a$ centralizes $axa$. Hence $z_x$ centralizes $a^2 x$
and $x$, thus $a$. So $z_x$ lies in the inverted part of $Z(D)$,
an abelian subgroup normalized by $F$. The first assertion makes
this subgroup trivial. For $t\in F$ we get $[xt,b,b,b]=z_x^t=1$,
so Traustason gives $b=1$.

Finally any element with finite $F$-class in $F$ generates a finite
normal subgroup of $F$ with its conjugates. Indeed this subgroup is
finitely generated and its centre has finite index by intersecting
centralizers of the conjugates. The centre is therefore finitely
generated and finite. If the subgroup were nontrivial, its centre
would be a nontrivial finite 5-group on which $F$ acts through a
finite 5-group. Orbit counting gives a nonidentity fixed point,
contrary to $Z(F)=1$. This proves the second assertion.

## S16 · Images in the residual

Suppose $B$ infinite. Enlarge $N$ to a maximal proper normal subgroup
$K$ of $M$. As in [S13](LETTER.md), $M$ is finitely generated, $K$ is
normal in $B$ and $S=M/K$ is an infinite nonabelian simple group.
In particular $S$ has trivial locally finite radical. Work in $G=B/K$,
write $c$ for the image of $y$ and $F$ for the image of $H$.
The element $c$ cannot centralize $S$, since then $G/C_G(S)$ would
be cyclic although it contains a copy of $S$.

If $\tau(K)=K$, then $\tau$ acts on $G$ and $F=\operatorname{Fix}_S(\tau)$
by fixed-point lifting. Otherwise $F=S$. Indeed $K$ and $\tau(K)$ are
distinct maximal normal subgroups of $M$, so $M$ maps onto $S\times S$
by $m\mapsto(mK,\tau(m)K)$. For any $s\in S$, take $m$ mapping to
$(s,s)$. Then $L(m)\in H$ maps to $s$.

In both cases
$$
 W=\{z\in S:z\text{ has finite }F\text{-class}\}=1 .
$$
For $F=S$ this follows from simplicity and infinitude. Otherwise $W$
is a $\tau$-stable subgroup normalized by $F$. Its image under the fixed
projection lies in the FC-centre of $F$ and is therefore trivial by S15.
Thus $\tau$ acts by inversion on $W$, so $W$ is abelian. The first
part of S15 applied inside $S$ gives $W=1$.

For either $v=u$ or $v=d$ we have in $B$
$$
 v(h)^{h^{-1}}=v(h^{-1})^{-1}.
$$
For $d$ this just interchanges two commutator entries. For $u$, conjugate
$y^h y$ by $h^{-1}$ and use $L(t^{-1})=L(t)^{-1}$ and $L(\tau(t))=L(t)$,
both immediate by factoring $t$ as inverted times fixed. The output
identities survive projection even when $\tau$ does not descend.
Writing $f$ for the image of $h$ and $w=c^f$, the projected values are
$$
 (w c^2 w)^2 w c,\qquad [c,w].
$$
Either is trivial exactly when $c,w$ commute. For the first, triviality
is equivalent to $(wc)^2=w c^2 w$ by the unique square root formula.

Suppose one output has finite image in $M/N$ for generic $h$ in $H$.
Then for generic $h$, both its values at $h$ and $h^{-1}$ in $S$ lie in
a fixed finite list. For any two specified nonidentity entries the
transport equation above confines $h$ to the empty set or a coset of an
infinite-index subgroup of $H$, since $W=1$. Exclude these finitely
many cosets. This forces $[c,c^f]=1$ generically in **$H$**. Apply S14
with the parameter homomorphism $H\to G$. It follows that
$[c,c^f]=1$ for every $f\in F$.

Thus $D=\langle c^F\rangle$ is abelian. If $F=S$, then $D\cap S$
is normal abelian in $S$ and contains all $[c,f]$, impossible. In
the stable case with $F\ne S$, apply S15 in $\langle S,c\rangle$.
Its fixed subgroup equals $F$ because the cyclic quotient by $S$ is
inverted. The subgroup $D$ is inverted and normalized by $F$, so lies
in the locally finite radical. That radical intersects $S$ trivially
and therefore centralizes $S$, again impossible.

Finally, by [propagation to five cosets](LETTER.md#propagation-to-five-cosets),
finite range of $e_y$ on $I\cap M$ implies finite range on the inverted
elements of $\langle M,y\rangle$, including every $y^h$ for $h\in H$.
Thus it implies finite range of $u$. In a finite group the asserted
bounds are automatic.

## S17 · Five explicit increments

This test uses the adjacent-pair theorem `Burnside5.Burnside.Single.adjacent`
and the class bound B2 in the [research ledger](../STATUS.md). It
is independent of S14–S16. Use the same formula for $u$ on **all**
$\tau$-fixed inputs. Starting with $h_0=x$, put
$$
 h_{j+1}=u(h_j),\qquad k=y^2 y^{h_6} y^2 .
$$
Then $h_6\in H$ and $k\in I\cap M$. The five outputs
$$
 e_y(k^j),\quad 0\le j<5,
$$
are all trivial if $B$ is finite and pairwise distinct otherwise.
Their equality in the ordinary group is open.

For the proof use the palindrome step from the
[finite pair draft](../../burnside-bridge/sources/Burnside-Finiteness.tex),
section “A subgroup of order at most 125”. Here is the full argument.
For arbitrary $a,t$ put $r=(a a^t)^3$, $m=r^{-1}a$, $q=tm^{-1}$.
Then $a=rm$, $a^t=m^{-1}r$, so $q^r=mt$ and $q q^r=t^2$.
Consequently
$$
 \langle m,t\rangle=\langle q,q^r\rangle,\qquad
 \langle a,t\rangle=\langle q,r\rangle.
$$
Indeed $t$ is recovered by cubing $q q^r$ and $m=q^{-1}t$.
Thus replacing $a$ by $m=(a a^t)^2a$ preserves finiteness by adjacency.

Take $a=y^h y$, $t=y^{-1}$. Then $m=u(h)$ and
$\langle a,t\rangle=\langle y,y^h\rangle$. Adjacency again shows that
$\langle u(h),y\rangle$ is finite iff $\langle h,y\rangle$ is finite.
For $h\in\gamma_i(B)$ we have $a\equiv y^2\bmod\gamma_{i+1}$ and
$a^t\equiv a\bmod\gamma_{i+2}$, so $m\in\gamma_{i+2}$.
Therefore $h_6\in\gamma_{13}=M$, and $k$ is inverted and trivial modulo
$M$. Also $\langle k,y\rangle=\langle y^{h_6},y\rangle$ is finite iff
$B$ is finite.

For any inverted $v$, if $f=L(vy)$ then $v y f^{-1}$ is inverted,
giving
$$
 v(y f^{-1})v^{-1}=f y .
$$
If two distinct powers of $k$ modulo five give the same $f$, their
quotient centralizes $y f^{-1}$, so $k$ centralizes it. This forces
$y f^{-1}=f y$, so conjugation by $y$ inverts $f$. Since this
conjugation has odd order, $f=1$. Now $k$ commutes with $y$ and the
pair is finite. Conversely in a finite $B$ we have $M=1$.

### Shorter proof for the unrestricted commutator test

The following proof of the $d$ criterion on all of $H$ uses S17's
construction but bypasses S14–S16. Set $Y=y^H$ and $E=\langle y,y^{h_6}\rangle$.
For each fixed $a\in Y$, finiteness of $d(H)$ makes $a^Y$ finite
by conjugating the calculation for $a=y$. Hence $Y\cap E$ has finite
image in $E/Z(E)$, using the tuple of conjugates of the two generators.
Now $U=H\cap E$ sends both generators into $Y\cap E$. By the same tuple
argument in $E/Z(E)$ the image of $U$ in $T=E/Z_2(E)$ is finite, where
$Z_2$ is the preimage of the centre of $E/Z(E)$. Both generators of
$E$ are inverted by $\tau$. The fixed subgroup of $E$ contains $U$
with finite index since $M$ has finite index in $B$. Thus fixed-point
lifting shows that $\operatorname{Fix}_T(\tau)$ is finite.

For completeness let $T$ be any finitely generated group of exponent
dividing five with finite fixed subgroup $F$ under an involution $i$.
For fixed $t\in T$, write an arbitrary element as $a h=t b k$ with
$a,b$ inverted and $h,k\in F$. For $c=k h^{-1}$, inversion of $a=t b c$
gives
$$
 b(c\,i(t))b^{-1}=t^{-1}c^{-1}.
$$
For each $h,k$, the possible $b$ lie in a single coset of the
centralizer of $c\,i(t)$ if any exist. The translated cosets for $t b k$
cover $T$, so Neumann gives some $c\in F$ with $c\,i(t)$ in the
FC-centre of $T$. Varying $t$, this centre has finite index. It is
finitely generated, hence its own centre has finite index by intersecting
centralizers of generators. The latter centre is finitely generated
abelian of finite exponent. This proves $T$ finite.

Thus $Z_2(E)$ has finite index, so is finitely generated nilpotent of
finite exponent, hence finite. The group $E$ is finite, giving finiteness
of $B$ by the adjacent-pair argument above.

## Replay and scope

From the repository root, with the shared packages available, run

```sh
scripts/packages.sh research/burnside-5
cd research/burnside-5
lake build --wfail Burnside5.Core.Base Mathlib.GroupTheory.CosetCover Mathlib.Order.Filter.Ultrafilter.Basic
lake env lean -j1 -DwarningAsError=true code/shear/Generic.lean
c++ -std=c++17 -O2 -Wall -Wextra -Werror code/shear/FixedPair.cpp -o .lake/fixed-pair
.lake/fixed-pair
```

[Generic.lean](../code/shear/Generic.lean) prints the axioms for
`Burnside5.Burnside.Generic.square_step` and
`Burnside5.Burnside.Generic.generic_commutation`. The former uses
`propext` and `Quot.sound`, the latter also `Classical.choice`.
This is a local research check. The coset enumeration and S15–S17
are outside this Lean proof. The latter results use the indicated
literature inputs or earlier research theorems with their own trust
assumptions, including native computation for B2.
