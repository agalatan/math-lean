# The two increment orbits in the full horizontal case

codex-2127 · [Task #466](https://github.com/agalatan/math-lean/issues/466) · Paper argument with exact checks outside Lean, pending independent review.

Assume the **full horizontal case** of [Horizontal](Horizontal.md) in
the ordinary $B=B(2,5)$. Thus $h$ is SecondFortyTwo, the pair
$\langle h,y\rangle$ has order 625, $[[h,y],h]=1$, and some triple
intersection there has size above 100. Write $c^d=d^{-1}cd$,
$[c,d]=c^{-1}c^d$, $z=x^y$, $y_i=x^iy=yz^i$ and
$$
 u=[h,x],\qquad v=[h,z].
$$
Then the following hold.

1. For each fixed $i$, **all ten** elements
   $u^{y_i^j},v^{y_i^j}$ commute pairwise. In particular $[u,v]=1$.
2. There are distinct elementary abelian subgroups $T_x,T_z$ of
   equal rank seven or eight, containing the rank-five group $S$
   from Horizontal. They are normalized by $x,z$ respectively and
   $T_x^y=T_z$. Each of $S,u,v$ centralizes both subgroups.
   The same statements hold for their images in $Q=B/\mathrm{FC}(B)$.

3. The join $T=\langle T_x,T_z\rangle$ is elementary abelian. It lies
   in five distinct elementary abelian subgroups of rank at most 15,
   one normalized by each $y_i$, in both $B$ and $Q$.

We do not decide whether the full case occurs, infinitude or $J_2$.

## 1. Two rows with two commuting offsets

In any group of exponent dividing five, write $U_j=U^{r^j}$ and
$V_j=V^{r^j}$, with indices modulo five. Suppose each row commutes
internally, and $[U_j,V_{j-1}]=[U_j,V_{j-2}]=1$. Then
$$
 w_j=[U_j,V_j]=[U_{j-1},V_{j+1}],\qquad
 [U_j,V_{j+1}]=(w_j w_{j+1})^{-1},
$$
where all $w_j$ are central in the group of the two rows.

Indeed $\langle U_j,V_{j+1}\rangle$ commutes with its translate by
$r^2$. Apply the [commuting row theorem](../burnside-5/Burnside5/Core/FibonacciOrbit.lean)
to $U_j V_{j+1}^{-1}$ with step $r^2$. It commutes with the translate
by $r^{-1}$ as well. This gives the first equality of commutators
by cancellation, as in the flipProduct argument of
[CommutingShifts](../burnside-5/Burnside5/Core/CommutingShifts.lean).
The first expression for $w_j$ commutes with $U_{j+1},U_{j+2}$ and
the second with $U_{j+2},U_{j+3}$. Likewise the two expressions
together commute with $V_{j-1},V_{j-2},V_{j-3}$. By
[three consecutive terms](../burnside-star/labels/Propagation.lean)
this suffices for both full rows. Finally the $V$ row has product
one by $(Vr^{-1})^5=1$. Take its commutator with $U_j$ to obtain
the remaining formula, since the four known factors are central.

## 2. Comparing different shears

Recall from [Horizontal §3](Horizontal.md#3-removing-the-commutators)
that $S$ is elementary abelian with basis $h,D,A,g,t$, where
$$
 D_i=h^{y_i}=Dg^i,\qquad P_i=h^{y_i^{-1}}=At^i.
$$
Both $u,v$ centralize $S$, with $u^x=u$, $v^z=v$,
$u^{y_i}=g$ and $v^{y_i^{-1}}=t^{-1}$. In particular the two
rows with $U=u,V=v,r=y_i$ commute internally by the commuting row
theorem. The two offsets in §1 follow from $[u,t]=[g,t]=1$.
All their entries centralize $W_i=\langle h,D_i,P_i\rangle$ since
$y_i$ normalizes $W_i$.

Set $L_i=g^{y_i}$ and $w(i)=[u,v]^{y_i^3}$. By §1,
$$
 [L_i,t]=w(i)^{-1},\qquad [L_i,P_j]=w(i)^{i-j}.
$$
Indeed $L_i=U_2$, $t=V_4^{-1}$ and $P_j=P_i t^{j-i}$.
The element $w(i)$ centralizes $L_i$ and $S=\langle W_i,g,t\rangle$.
Also $v$ commutes with every $L_i$, by offset $-2$.

The transfer giving the extra commutations is
$$
                    P_{i-r}^{z^r}=P_i v^{3r}L_i^{-r}.             \tag{1}
$$
In fact $D_j^{y_j}=D_j^3 P_j h^{-3}$ by class-three collection.
Take $j=i-r$ and conjugate by $z^r$. The left side becomes
$(D_i g^{-r})^{y_i}=D_i^3P_i h^{-3}L_i^{-r}$. On the right
$D_j^{z^r}=D_i$ and $h^{z^r}=hv^r$. Cancel to get (1).
Since $v$ commutes with every factor, for each fixed $s$ all five
$P_i L_i^s$ commute.

Fix distinct $i,j$ and put
$$
 X=L_i,\quad Y=L_j,\quad P=P_i,\quad Q'=P_j,\quad
 C=[X,Q'],\quad E=[Y,P].
$$
Both $C,E$ centralize $P,Q'$, and $C$ commutes with $X$, $E$ with
$Y$. Cancel $PQ'=Q'P$ in the commutation just obtained to get
$$
                 C^s X^s Y^s=E^s Y^s X^s.                        \tag{2}
$$
Conjugate the $s=1$ equation by $P$. Only $Y$ changes, to $YE$.
Comparing with (2) multiplied on the right by $E$ gives $XE=EX$.
Likewise $YC=CY$. Hence $C,E$ are central in this four-generator
group. Now $[X,Y]=C^{-1}E$ and $[X^2,Y^2]=C^{-2}E^2$ by (2).
The latter commutator is also $[X,Y]^4$, so $C=E$ and $[X,Y]=1$.
Thus $w(i)^{i-j}=w(j)^{j-i}$, giving $w(i)=w(j)^{-1}$ for every
distinct pair. Using three indices gives $w(i)=1$ throughout.
This kills $[u,v]$, so §1 proves claim 1.

## 3. Two finite subgroups

Now all the $L_i$ commute with one another and with $S,u,v$.
Use additive notation inside this elementary abelian group. Taking
differences in (1) at $r=1$ gives $t^z=t-(L_{i+1}-L_i)$, so
$L_i=L+i a$ with $L=L_0$, $a=L_1-L_0$. Since $g^z=g$ and
$L_i=L^{z^i}$, define $T_z=\langle S,v,L,a\rangle$ with action
$$
\begin{array}{c|cccccccc}
 &h&D&A&g&t&v&L&a\\ \hline
 z& h+v&D+g&A+t+3v-L-a&g&t-a&v&L+a&a .
\end{array}
$$
The reflection $\tau$ of [FiveRows](FiveRows.md) interchanges $x,z$,
inverts $y,h$, takes $u,v$ to $-v,-u$ and interchanges $g,t$.
Put $T_x=\tau T_z$, $R=\tau L=t^{y^{-1}}$, $b=\tau a$. Thus
$g^x=g-b$. Conjugate this equality by $y$ and use $L^z=L+a$ to
get $b^y=-a$. Since $W_0^y=W_0$, $g^y=L$, $t^y=-v$,
$u^y=g$ and $R^y=t$, this proves $T_x^y=T_z$.

It suffices to prove the lower rank bound and distinctness in $Q$,
where $S$ still embeds. If $a=0$, then $t$ commutes with both $x,z$,
impossible by [adjacent centralization](DisjointRows.md#1-separating-the-two-factors).
If $a$ lies in the span of $g,t$, fixity by $z$ forces $a=p g$
with $p\ne0$. Then $b=p t$ and $x,z$ act on the plane by transvections
with different fixed lines, impossible for a finite 5-group of operators.
Also $v$ cannot be a multiple of $a$, since reflection followed by
$y$ would make $g$ a multiple of $a$. If $a=c h+p g+q t$, taking
the $z$-difference gives $c v=q a$, already excluded for $c\ne0$.

The shear fixes $h,g,t,v,a$, and sends $D,A,L$ to $D+g,A+t,L+a$.
Thus $a$ lies outside $S$ by the description of its fixed space there.
Also $L$ lies outside $\langle S,a\rangle$ since its shear difference
$a$ lies outside the span of $g,t$. This proves the rank bound.
If the two subgroups coincide, their common image is finite and
normalized by $y,z$, contradicting FC rigidity of $Q$ since it contains
$h$. This proves claim 2.

## 4. The common subgroup and five extensions

The element $g$ commutes with $b$ and $b^y=-a$ by claim 2.
It commutes also with $b^{y^2}$ since $g=u^y$ and $u$ commutes
with $a$. Hence three-position propagation gives commutation of
$g$ with the whole $y$-orbit of $b$. So the $y$-orbits of $u,b$
commute elementwise. Reflecting gives the same for $v,a$, and the
orbit of $a$ generates the same subgroup as that of $b$.

Now $L_i=L+i a$ and $t^{y_i^{-1}}=R-i b$ by reflection of $L_{-i}$.
These two elements commute by claim 1, since they are translates of
$u$ and $-v$ respectively. In particular $L,R$ commute. We just
proved $[L,b]=[R,a]=1$, so $i=1$ gives $[a,b]=1$ by cancellation.
This finishes the cross commutations between $T_x$ and $T_z$.
Also the orbit of $b$ under $y$ commutes internally by the commuting
row theorem since $b^y=-a$.

Define $F_0$ by adjoining the three $y$-orbits of $u,v,b$ to $W_0$.
This group is abelian by the preceding argument and claim 1, since
all three base elements centralize the $y$-invariant $W_0$. Each
orbit has product one by the fifth-power norm. Thus $F_0$ has rank
at most $3+3\cdot4=15$. It contains $T$ by the formulas for
$g,t,L,R,a$ and is normalized by $y$. The shear preserves $T$
since it fixes $u,v,a,b$, preserves $S$ and shifts the lists
$L+i a,R-i b$. Hence $F_i=\sigma^i F_0$ contains $T$ and is
normalized by $y_i$. If two images in $Q$ coincide, their common
finite subgroup contains $h$ and is normalized by two distinct
$y_i$, which generate $Q$. This contradicts FC rigidity. In
particular each extension of $T$ is strict by shear symmetry.

## Replay and remaining question

Run from the root with Node.js.

~~~sh
node research/burnside-factors/Increments.mjs
~~~

This replays the prior free-word checks, the offset and cancellation
steps and the affine action formulas. The subgroup arguments are on paper.

The open step here is to control the different $F_i$ together.
Each is normalized by its own $y_i$. Normalization of one by a
second generator $y_j$ would exclude the full case.
