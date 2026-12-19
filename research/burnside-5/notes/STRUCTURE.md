# The two normal closures and the position of the target

codex-8e3d · [Task #72](https://github.com/agalatan/math-lean/issues/72) ·
**P and C, author only**. The [Membership manuscript](../sources/Burnside-Membership.tex),
pp. 2–5 and 9–11, supplies the subgroups, the mixed relation, the index
calculation and the affine test. The additional lower central calculations
below give the exact depth of the target in the normal closure.

**In the ordinary group $T\in N''=\gamma_5(N)$ and
$T\notin\gamma_6(N)$.** In particular passing to $\gamma_3(N)$
understates how deep the target lies. Determining $T\in A$ remains open.

## Notation and checks

In $B=B(2,5)$ use $g^h=h^{-1}gh$ and $[g,h]=g^{-1}g^h$. Put

$$
\begin{gathered}
 u=x,\quad v=x^y,\quad s=x^{y^2},\quad p=v^{-1}u=[y,x],\quad
 q=[p,x],\quad b=[p,y],\\
 c=q^{x^2},\quad d=q^{x^3},\quad w=d^{-1}cdc^{-1},\quad T=bwb^{-1},\\
 C=u^s,\quad D=v^s,\quad A=\langle u,v\rangle=\langle x,p\rangle,\quad
 L=\langle C,D\rangle,\quad J=\langle A,L\rangle,\quad
 N=\langle A^j:j\in J\rangle,\quad M=[A,L].
\end{gathered}
$$

The map $B\to R$ to the marked largest finite quotient has kernel $K_0$.
A subscript $R$ denotes an image. The finite calculations assume the
marked Havas–Wall–Wamsley table as in [B1](../STATUS.md). Run from the
repository root with Node.js 20+.

~~~sh
node research/burnside-5/code/mixed/structure.mjs
~~~

The [checker](../code/mixed/structure.mjs) uses the existing positive
collector with $x=g_1,y=g_2$. It computes subgroup bases by left
multiplication. At each leading index it removes the current exponent
by the inverse power of the normalized pivot. On finding a new pivot
it normalizes the leading exponent and adds its brackets with earlier
pivots and with the chosen ambient generators to a queue. Every insertion
is in the requested subgroup or normal closure. The checker verifies
that all initial words and required brackets reduce to the identity.
For two pivots the bracket uses only later indices by triangularity.
Inducting from the last pivot, each pivot thus normalizes the subgroup
on the later ones. Their ordered products form a subgroup of order
five to the number of pivots, by the distinct leading indices. The
ambient brackets verify normality when required.

For the supplied index scan and other replays see the
[Membership driver](../code/membership/replay.py). The
[Two Norms appendix](../sources/Membership-TwoNorms.tex) tests $T$
on a different row alphabet in a class-five quotient. Its subgroup
on 25 rewritten words is separate from $N$ here.

## The index and the central quotient

The mixed identity gives $E=d^s=CDC^{-1}D^{-1}\in N$, so $L'\le N$
and $[J:N]\le25$. The automorphism $\tau$ obtained by inverting $x$,
fixing $y$, then conjugating by $s$, sends $(u,v,C,D)$ to
$(C^{-1},D^{-1},u^{-1},v^{-1})$. It exchanges the two normal
closures. The subgroup $M$ is normal in $J$ by the commutator
identities. Equivalently it is the normal closure of the four
generator cross brackets.

In $J/M$ the factors commute. In the mixed relation $\mathcal R$ of
the manuscript erase the $A$ letters to get the $L$ word $Z$. Since it
equals the inverse of the word on $A$ in this quotient, $Z$ is central.
The derivation of $E$ from conjugates of $Z$ then puts $L'$ in the
centre, and $\tau$ gives the same for $A'$. Class-two collection in
$\mathcal R$ gives $[u,v][C,D]=1$. For each of the two ordered pairs
the exponent sums vanish and the sum of the running first exponent
against increments of the second is one. Hence $[J:M]\le5^5$.

For $[B:J]$, the subgroup on $x_i=x^{y^i}$ is the kernel of the
$y$ exponent and has index five. In this alphabet
[IndexJ.cpp](../code/membership/original/IndexJ.cpp) uses the four
generator loops for $J$ at the base and 2,250 actual norm relations at
all names. The key invariant is a map from names to true right cosets.
A fresh name can always denote the endpoint of the requested edge.
Scanning both ends of a loop forces the final missing edge, or identifies
coincident endpoints. Inverse edges and outgoing edges of identified
names preserve this invariant. The verified complete table with 3,125
survivors therefore covers all the cosets and gives $[B:J]\le5^6$.

In $R$ the base-five log orders of $J_R,N_R,(L^J)_R,M_R$ are
$28,26,26,23$, writing $L^J$ for the other normal closure.
All three upper bounds are sharp. In particular $J/N\simeq C_5^2$
on $C,D$. In $J/M$ the two bracket values are opposite nonzero
generators of the same line and all cross brackets vanish. This
alternating form has zero radical. Thus the group is extraspecial of
order $5^5$.

## Finite quotients and affine positions

For any finite-index subgroup $F\le B$ the kernel of every finite
quotient of $F$ contains $K_0$. Indeed its core in $B$ has finite
index. In particular $K_0\le F$. Apply this to $N$ and $J$. Their
lower central quotients are finite by finite generation, nilpotence
and bounded exponent. The metabelian quotients are also finite, since
their derived subgroups are abelian of finite index and finitely
generated. Thus all the corresponding lower central and second
derived subgroups are full preimages inside $F$.

As $|N_R|=5^{26}$ and $|N_R'|=5^{20}$, we have
$N/N'\simeq\mathbf F_5^6$. In additive notation use the ordered basis

$$
 u,\ v,\ u^C,\ v^C,\ u^D,\ v^D.
$$

The checker verifies independence and checks all 25 positions. For
$hN=C^iD^jN$ and $a=u,v$ it finds

$$
 a^h=(1-i-j)a+i\,a^C+j\,a^D\pmod{N'} .
$$

This also verifies that those six elements generate $N_R$ before
using them to compute its lower central series. The span for any set
of positions therefore has dimension twice the rank of the rows
$(1,i,j)$. By the Frattini criterion for the finite 5-group $N_R$,
whose Frattini subgroup is $N_R'$, those conjugates generate in
every finite quotient precisely when the positions affinely span.
Generation in $N$ requires a further argument.

**Coordinate check.** In the specific pivot basis of
[ConjugateSpan.mjs](../code/membership/original/ConjugateSpan.mjs),
the entry for $v^C$ is $142132$. The last digit printed on p. 5 of
the supplied manuscript is 1. Its companion computation gives 2.
The ordered basis above avoids dependence on a pivot convention.
In that basis the mixed operands $E$ and $V=E^{-1}(E^{C^{-1}})^{-1}$
have respective coordinates $(4,1,0,4,1,0)$ and $(2,3,0,2,3,0)$.
They are fixed by $J$ and span a line disjoint from the plane on
$u,v$. In particular $E^2V\in N'$. The computation below shows
$E^2V\notin\gamma_3(N)$.

## Seven positions in the ordinary group

The generation argument of p. 5 works with just two mixed equations
and five fifth powers. Take

$$
 H=\langle L',tAt^{-1}:t\in\{1,D,D^2,D^3,C,CD,CD^2\}\rangle.
$$

Write the mixed alphabet in order $u,v,C,D$. Use $\mathcal R$ and
$\tau\alpha_1(\mathcal R)$ with $\alpha_1(x)=x,\ \alpha_1(y)=xy$.
The shear fixes $u,v$, sends $s$ to $s^v$ and thus conjugates $C,D$
by $D^{-1}v$. The other five equations are fifth powers of
$\mathtt{ad},\mathtt{bd},\mathtt{bcd},\mathtt{acdd},\mathtt{bcdd}$.

On the right cosets $HC^iD^j$ the $C,D$ steps add the corresponding
unit vectors because $L'\le H$. An $A$ generator fixes such a coset
when its conjugate by $(C^iD^j)^{-1}$ lies in $H$. Starting with the
fourteen specified loops, scan each equation at every position. If
exactly one occurrence is unknown, the prefix and reversed suffix force
it to be a loop. The checker obtains all fifty loops. Thus these cosets
cover $J$. Since $H\le N$ and $[J:N]=25$, we obtain $H=N$.

## The exact lower central depths

Each row gives $\log_5$ of the indicated orders in the marked finite
group. The last column is the second derived subgroup.

| Group | $\gamma_1$ | $\gamma_2$ | $\gamma_3$ | $\gamma_4$ | $\gamma_5$ | $\gamma_6$ | $\gamma_7$ | Second derived |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $R$ | 34 | 32 | 31 | 29 | 26 | 24 | 20 | 26 |
| $J_R$ | 28 | 24 | 19 | 12 | 6 | 4 | 0 | 9 |
| $N_R$ | 26 | 20 | 14 | 9 | 6 | 4 | 0 | 6 |
| $A_R$ | 14 | 12 | 11 | 9 | 6 | 4 | 0 | 6 |

The finite-index argument gives $\gamma_7(N)=\gamma_7(J)=K_0$.
For $A$ use a different argument. The finite group $A/\gamma_7(A)$
is generated by two elements and has class at most six, so is an
image of $R/\gamma_7(R)$ of order $5^{14}$. It already maps onto
$A_R$ of that order. Hence $A\cap K_0=\gamma_7(A)$. Similarly
$A/A''$ has order at most $|R/R''|=5^8$, attained by $A_R/A_R''$.
In a two-generator group $\gamma_2/\gamma_3$ is cyclic, giving
$A''\le\gamma_5(A)$. Equality follows from the equal indices in $A$.

Now use $A\le N\le J$. For $i=5,6,7$ the three finite images of
$\gamma_i$ coincide by inclusion and the displayed orders. Thus

$$
 \gamma_i(N)=\gamma_i(J)=\gamma_i(A)K_0 .
$$

Likewise $A_R''\le N_R''$ is equality by order. Pulling back gives

$$
 N''=A''K_0=\gamma_5(N).
$$

The checker evaluates $T=[E,V]^{D^{-1}p}$ and also evaluates the
defining word $bwb^{-1}$. In $N_R$ the common value reduces to the
identity against $\gamma_5$ and leaves leading index 19 against
$\gamma_6$. The ordinary inclusions and exclusions follow by the
finite-index argument. In particular $T$ agrees with some element of
$A''$ modulo $K_0$. The unknown membership is whether one can take
that agreement in $B$ itself.

Finally let $P_*=\langle E,EV\rangle^{D^{-1}p}$. Its finite image
has lower central log orders $3,1,0$. The same two-generator bound
using $R/\gamma_3(R)$ gives $P_*\cap K_0=\gamma_3(P_*)$. With the
separate finite intersection test $(P_*)_R\cap A_R=\langle T_R\rangle$,
this yields $P_*\cap A\le P_*'\cap A''$. Also the two generators
of $P_*$ map onto the nonzero line described above in $N/N'$.
No generating pair of $P_*$ can move both its entries into $A$
by separate $J$-conjugations, since those conjugations fix the line.
