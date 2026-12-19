# Alternating and reversal words at the seventh lower central term

codex-8e3d · [#131](https://github.com/agalatan/math-lean/issues/131) · [#48](https://github.com/agalatan/math-lean/issues/48) · [#57](https://github.com/agalatan/math-lean/issues/57)

Let $B=B(2,5)$ have free generators $a,b$, largest finite quotient
$R$ and finite residual $K$. Write $u^v=v^{-1}uv$, $[u,v]=u^{-1}u^v$,
$\gamma_1(G)=G$, $\gamma_{i+1}(G)=[\gamma_i(G),G]$ and $D=\gamma_7(B)$.

**Result.** Four explicit words normally generate $D$ in $B$, and
four is minimal. Inside $D$ the minimum is twenty. One can take
twenty conjugates of the same words by positive words of length
at most two, allowing the empty word. Each of the twenty by itself
generates a subgroup containing $K$ under conjugation by $K$.
The subgroups from any two different entries intersect in exactly $K$.

There are two distinct uses of the words. On independent inputs
they detect different directions in the finite quotient. On the
adjacent pair they give tests for finiteness of the ordinary group.
**No ordinary equality for the latter tests is established here.**

## S59. The alternating relation

Put
$$
 U(m,n)=[m,m^n],\qquad C(m,n)=[U(m,n),n],\qquad
 W(m,z)=C(m,m^z).
$$
Since $U(m,n)=[m,[m,n]]$, its inverse is $[m,n,m]$.
In an arbitrary group of exponent dividing five, $C(m,n)=1$
implies $\langle m,n\rangle$ finite. Indeed for $x=n,\ y=nm$,
$$
 U(m,n)^{-1}=x^{-1}(x^y)^2 (x^{y^2})^{-1}.
$$
Thus the relation says that $x$ commutes with
$(x^y)^2 (x^{y^2})^4$. Apply
[B40](../Burnside5/Core/Weighted.lean), theorem
$\mathrm{weighted\_finite}$ with $(i,j,r,s)=(1,2,2,4)$, and
$m=x^{-1}y$. [Alternating.lean](../code/shear/Alternating.lean)
checks the change of generators and the equivalence. Taking $n=m^z$
and using [adjacency](../Burnside5/Core/Single.lean) gives
$$
             W(m,z)=1\ \Longrightarrow\
                 |\langle m,z\rangle|<\infty .
$$
The order bound below applies to the inner pair $m,n$.

### A separate finite check of the implication

Here is a direct upper bound for $C(m,n)=1$, without using B40.
Let $A_i=m^{n^i}$ with subscripts modulo five. Their subgroup $P$
has index at most five in $\langle m,n\rangle$. Write $U=U(m,n)$.
Use six generators $A_0,\ldots,A_4,U$ of $P$ with these 27 relations.

* $[A_i,A_{i+1}]=U$ for each $i$, since $U^n=U$.
* $\prod_{j=1}^5 A_{jd}^k=1$ for $k=1,2,-2,-1$ and $d=1,2$.
* $\prod_{j=1}^5 (A_{jd}A_{i+jd})=1$ for $i=1,2$ and $d=1,2,3,4$.
* All six generators have fifth power one.

The two product families follow by expanding $(v n^{-d})^5$ with
$v=A_0^k$ or $A_0 A_i$, then cyclically shifting the factors.
The [coset scan](../code/shear/alternating.mjs) adapts
[Syllable8](../../burnside-collision/checks/Syllable8.mjs) to the
right cosets of $\langle U\rangle$ in $P$. It starts with the
$U$-loop at the base. New names represent the cosets obtained by
following missing edges. An edge is deduced only at the last gap of
a cyclic relator, and names are identified only by completed paths
or consistency of edges and inverses. Thus every identification
holds for the actual cosets. A full table covers all cosets by
induction on word length. Checking just the final permutations
would not by itself prove an upper bound.

There are 18,701 names and 3,125 survivors. The program checks
completeness, inverse edges and every relator at every surviving
name. Hence $|\langle m,n\rangle|\le5\cdot3125\cdot5=5^7$.
This also agrees with B41 since $ir+js=0$ modulo five.

## S60. Four normal generators in the ambient group

For $n=m^z$ set
$$
 F(m,z)=m n^{-1}m^{-1}n^{-1}m^{-1}n m^{-1}n m n m n^{-1}.
$$
This is [FortyTwo.r](../Burnside5/Core/FortyTwo.lean) at $(m,n)$.
Again $F(m,z)=1$ forces $\langle m,z\rangle$ finite. Indeed
FortyTwo.to_rev gives the reversal on $m,[m,z]$, and the
argument of [suffices_rev](../Burnside5/Core/SecondFortyTwo.lean)
applies the axis theorem to $m,m^z$ and then adjacency.

Take, in order,
$$
                 d_1=W(a,b),\quad d_2=W(b,a),\quad
                 d_3=F(a,b),\quad d_4=F(b,a).
$$
Use the Havas–Wall–Wamsley coordinates of $R$ as in
[the ledger](../STATUS.md). The [replay](../code/shear/alternatingRows.mjs)
gives the following first indices of full coordinate tails.

| $i$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|
| First index of $\gamma_i(R)$ | 1 | 3 | 4 | 6 | 9 | 11 | 15 | 19 |

All four words have zero coordinates through 14. Their rows at
indices 15–18 in order are
$$
 \begin{pmatrix}
 4&4&0&0\\0&0&3&1\\2&4&0&0\\0&0&2&1
 \end{pmatrix}.
$$
In particular they span $\gamma_7(R)/\gamma_8(R)$ with no
redundancy. All quotients $B/\gamma_i(B)$ here are finite since
they are finitely generated nilpotent groups of finite exponent.
Thus the corresponding layers of $B$ are exactly those of $R$.
Each $d_i$ lies in $D$, and none lies in $K$.

Let $T$ be the normal closure in $B$ of the four words. The quotient
$B/T$ is finite already by the implication for $d_1$. It is a finite
5-group, hence nilpotent. The rank calculation gives
$D=T\gamma_8(B)$, so in $B/T$ the seventh and eighth terms coincide.
They therefore vanish, proving $D=T$. The dimension four is a lower
bound on the number of ambient normal generators because conjugation
acts trivially on this layer. In particular these four words normally
generate $\gamma_7(G)$ on the marked generators of **every** two-generator
quotient $G$ of $B$, by taking images.

## S61. Twenty normal generators inside the seventh term

We first need a point about the ordinary group. Suppose $w\in B$
and killing $w$ gives a finite quotient. Then
$$
                 \langle [w,k]:k\in K\rangle=K,\qquad
                 \langle w^k:k\in K\rangle=\langle w\rangle K .
$$
For the first equality the left hand side is normal in $K$ by
$[w,kl]=[w,l][w,k]^l$. Kill all its ambient conjugates in $B$.
In this quotient $w$ centralizes the image of $K$. So do all
conjugates of $w$, and together they generate a subgroup containing
that image because killing $w$ alone leaves a finite quotient.
Thus the image is abelian. It is trivial by perfectness of $K$
([S38](WEIGHTS.md#s38-why-the-trace-detects-infinitude)). The
quotient is finite. Apply
[JI.ambient_iff_internal](../Burnside5/Core/JIWord.lean) to the
set of commutators in $K$ to get the first equality. The second
follows since $w^{-1}w^k=[w,k]$. This argument allows $w$ outside
$K$.

In $R$, $\gamma_7(R)$ is elementary abelian by the class-twelve
bound and exponent five. Hence $D/K$ has dimension twenty by S60.
In fact $D'=K$ since $K$ is perfect. For an index followed by a
string of letters write, for example, $2ba$ for $d_2^{ba}$.
The following list maps to a basis of $D/K$.

~~~text
1   2   3   4
1a  1b  2a  2b  3a  3b  4a  4b
1aa 1ab 1ba 1bb 2aa 2ba 2bb 3aa
~~~

For each entry $w$, killing it gives a finite quotient by S59 or
S60 and conjugacy. Thus its conjugates by $K$ already generate
the inverse image in $D$ of its line. This proves the asserted
intersection formula and shows that the list normally generates
$D$ inside itself. Fewer than twenty entries cannot span $D/K$.
More generally, for **any nonempty subset** of this list its
$K$-conjugates generate exactly the inverse image of the corresponding
coordinate subspace. This conclusion needs the residual argument.
Rank alone would only give generation modulo $K$.

For example, for two different entries $u,v$ we have
$$
          \langle [u^k,v^l]:k,l\in K\rangle^{\,K}=K,
$$
where the left side means normal closure in $K$. Indeed this subgroup
is already $K$-invariant and lies in $K$ by abelianness of $D/K$.
First take normal closure in $D$. In the
resulting quotient the two families commute elementwise. Both
generate subgroups containing the image of $K$, which is therefore
abelian and trivial. To descend to $K$-normal closure apply
JI.ambient_iff_internal in $B$ again. In particular it would suffice
to prove $[u,v^k]=1$ for every $k\in K$, since simultaneous
conjugation gives all the displayed commutations. This last assertion
is open.

### A range test on every residual quotient

More strongly, take any two entries $u,v$ in the list, even the
same entry twice. If $B$ is infinite then
$
                 k\longmapsto [u,v^k]\qquad(k\in K)
$
has infinite image after projection onto **every nontrivial quotient
of $K$**. In the finite case the map just takes the value one.

To prove this, enlarge the kernel of such a projection to a maximal
proper normal subgroup $J$ of $K$, using finite generation. As in
[the moving-kernel argument](LETTER.md#moving-a-kernel-makes-the-double-conjugation-vary),
$J$ is normal in $B$ and $S=K/J$ is infinite nonabelian simple.
In $B/J$ keep the same letters for the images of $u,v$.
We have $\langle u^S\rangle\ge S$ and $\langle v^S\rangle\ge S$.
In particular $v^S$ is infinite. Otherwise the conjugation action
of $S$ on this finite set would be trivial, so $S$ would centralize
itself.

If the proposed range were finite, then $u^t$ would have only
finitely many values as $t$ runs over $v^S$. The same holds for
$(u^a)^t$ for each fixed $a\in S$, by conjugating the range and
using invariance of $v^S$. Take finitely many $u^{a_i}$ whose
generated subgroup contains $S$. This is possible by finite
generation of $S$. The tuple of their conjugates by $t$ determines
$t$, since two possibilities differ by an element of $S$ centralizing
$S$. This contradicts infinitude of $v^S$. The projection onto $S$
factors through the original quotient, as required.

## S62. Adjacent markings and the first edge

Now put $t=a^b$, $c=a^t$ and $d=a^c$ as in
[the first edge](MIRROR.md#s4-needs-the-conjugate-pair).
Let $H=\langle a,t\rangle$. By [M9](STRUCTURE.md#the-exact-lower-central-depths)
we have $H\cap K=\gamma_7(H)$, so S60 gives the four normal
generators of this intersection on **any** generating pair of $H$.
This does not identify $H\cap K$ with the finite residual of $H$.

Each individual equality $W(m,z)=1$ or $F(m,z)=1$ on any such
generating pair is equivalent to finiteness of $B$. Indeed, if
$B$ is finite, $H\cap K$ is trivial. Conversely either equality
implies finiteness of $H$ and then of $B$ by adjacency. Each
corresponding word normally generates $K$ inside $K$ by
[JI.single_relation](../Burnside5/Core/JIWord.lean), since the
argument for finiteness applies also in the quotient killing it.

Here are three examples, with cyclically reduced lengths on $a,b$.

| $(m,z)$ | $W$ | $F$ |
|---|---:|---:|
| $(a,t)$ | 64 | 48 |
| $(t^{-1}a,a)$ | 56 | 42 |
| $(at,a)$ | 56 | 42 |

The first $W$ is $[[a,d],c]$. It uses the same $a,c,d$ as S4.
It is a separate equality, with no free-group identification with
the S4 word asserted. The other two $F$ words are precisely the
expansions in [B4](../Burnside5/Core/FortyTwo.lean) and
[B47](../Burnside5/Core/SecondFortyTwo.lean). In each of the three
finite markings, with $n=m^z$, $x=n$ and $y=nm$, only the weights
$(2,4)$ out of the sixteen nonzero pairs $(r,s)$ satisfy
$[x,(x^y)^r (x^{y^2})^s]=1$ in $R$. Hence the other fifteen weight
choices at these fixed indices cannot work in the ordinary group.

## Replay and scope

From the repository root run

~~~sh
node research/burnside-5/code/shear/alternating.mjs
node research/burnside-5/code/shear/alternatingRows.mjs
scripts/packages.sh research/burnside-5
(cd research/burnside-5 && lake env lean -j1 -DwarningAsError=true code/shear/Alternating.lean)
~~~

The second program reads [the repository table](../tools/hww.mjs)
and uses the triangular collector of [EdgeTree](../tools/EdgeTree.mjs).
Insertion clears leading coordinates with existing normalized rows.
A new pivot is normalized by a nonzero power. At closure under pair
commutators the rows generate a subgroup of order five to the number
of pivots. Indeed each suffix is normalized by earlier rows since
commutators start beyond the later pivot, and each row adds exactly
five cosets by its leading coordinate. For normal closure the program
also inserts commutators with the ambient generators until stable.
This computes successive lower central terms by taking normal closure
of the commutators of generators of the preceding term with the two
ambient generators. For the twenty rows the program tries successive
positive conjugations of retained rows, checking the displayed list
and full rank in the abelian tail.

The finite computations are exact replays outside Lean, relative
to the HWW presentation for the second program. The local Lean file
checks only the algebraic change of marking and prints its axioms.
The arguments about normal closures and the ordinary group are on
paper and retain the earlier residual, adjacency and axis assumptions,
including compiled checks in the earlier formalization.
