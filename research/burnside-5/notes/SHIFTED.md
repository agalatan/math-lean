# The shifted alternating relation

codex-8e3d · [#138](https://github.com/agalatan/math-lean/issues/138) · [#48](https://github.com/agalatan/math-lean/issues/48#issuecomment-7874674537) · [#57](https://github.com/agalatan/math-lean/issues/57)

Let $G=\langle m,n\rangle$ have exponent dividing five. Write
$u^v=v^{-1}uv$, $[u,v]=u^{-1}u^v$, $m_i=m^{n^i}$ and put
$$
\begin{gathered}
 g=n^{-2}m,\quad A=[m,m_1^2],\quad B=[m_2^{-1},m_1^{-2}],\\
 I=[A,g],\qquad S=[[m,m_1],m^2 n].
\end{gathered}
$$
This $B$ denotes a word value. Since $m^{m^2 n}=m_1$, $S$ is the
[S59](ALTERNATING.md#s59-the-alternating-relation) test with shifted
second generator. The question is whether $I=1$ implies $S=1$.
One can also assume all eight [S65 equations](EDGELAW.md#constraint-on-a-putative-infinite-model).
**Neither implication is proved here.** The shift in $S$ changes
the second generator inside S59. It does not supply the missing
outer shifts of the marked first edge.

## S66. The product test

For arbitrary $m,n$ the two relations $S=1$ and $AB=1$ are
equivalent. Each implies $I=1$. Under **just** $I=1$ we have
$$
 G\text{ finite}\quad\Longleftrightarrow\quad S=1
 \quad\Longleftrightarrow\quad AB=1
 \quad\Longleftrightarrow\quad [m_2,m_3^2 m_1^2]=1.
$$

Here is the ordinary direction. If $S=1$ apply S59 to $m,m^2n$.
For the product, put $v=m_1$, $f=v^2$, $t=n f^{-1}$. Directly,
$$
 AB=[f,(m\,m_2^{f^{-1}})^{-1}]^m,\qquad
 v^{t^{-1}}=m,\qquad v^t=m_2^{f^{-1}}.
$$
Thus $AB=1$ makes $v$ commute with $v^{t^{-1}}v^t$, since $v$ is
a power of $f$. The [centered product theorem](../Burnside5/Core/CenteredProduct.lean)
makes $\langle v,t\rangle$ finite. It contains $n=tf$ and $m$.
Finally $I=1$ gives $A=A^{g^{-1}}=[m_3^2,m_2^{-1}]$, so
$$
                 AB=[m_3^2 m_1^2,m_2^{-1}]^{m_1^{-2}}.
$$
This also gives the last equivalence directly.

For the other direction use the marked Havas–Wall–Wamsley group
$R$, the largest finite image of the ordinary free group $F=B(2,5)$.
The [exact replay](../code/shear/shiftedRows.mjs) uses the collector
and normal closure routine of [S60](ALTERNATING.md#s60-four-normal-generators-in-the-ambient-group).
In the table each entry denotes the normal subgroup generated
in $R$ by the indicated values at its marked generators.

| Inputs | Pivots | Index |
|---|---|---|
| $I$, $S$, or $AB$ separately | $6,9,\ldots,34$ | $5^7$ |
| All four simultaneous powers of $I$, together with $S,AB$ | $6,9,\ldots,34$ | $5^7$ |
| $I$ and its swap, or $S$ and its swap | $6,7,9,\ldots,34$ | $5^6$ |
| All eight, both shifts and $AB$ | $6,7,9,\ldots,34$ | $5^6$ |
| All eight and the unshifted $[[m,m_1],n]$ | $6,\ldots,34$ | $5^5$ |

Equality of orders gives equality of the nested subgroups, by checking
the joins. The first join was checked even with the extra relator
$((g^{n^{-1}})^2(g^n)^2g) A^{-2}$. Every finite pair factors through
$R$. Thus in any finite pair $I=1$, $S=1$ and $AB=1$ are equivalent.
In particular the unshifted relation fails in a finite model of all
eight equations. In the **ordinary** $F$ the normal closures of $S$
and $AB$ are equal of index $5^7$, since killing either already
forces finiteness. For $I$ alone we know only the largest finite image.

There is an alternative test requiring only a commutation. Under
$I=1$ the equality $[A,A^n]=1$ is equivalent to finiteness. Indeed
$A^{m^{-1}}=A^{n^{-2}}$. If the row of $A$ under $n$ commutes at
one edge, it is abelian by the [commuting row theorem](../Burnside5/Core/FibonacciOrbit.lean)
and $A$ commutes with $A^{m^{-1}}$. By [adjacency](../Burnside5/Core/Single.lean)
$\langle A,m\rangle$ is finite. This equals $\langle m,m^{m_1^2}\rangle$.
Apply adjacency twice more, using $\langle m,m_1^2\rangle=\langle m,m_1\rangle$.
Conversely the largest finite image for $I$ has class at most four
(the tail from coordinate 9 is $\gamma_5(R)$) and $A\in\gamma_3(G)$.

## S67. Five signed cases in the ordinary group

The sign matters. Under $I=1$,
$$
 AB^{-1}\in\langle g\rangle\quad\Longleftrightarrow\quad
 [m,m_1]=1.
$$
Also $A\in\langle g\rangle$ alone forces $[m,m_1]=1$.
In particular in any infinite solution of $I=1$ the commuting pair
$g,A$ generates an elementary abelian group of order 25.

Here is the finite-index argument. Put $g_i=g^{n^i}$ and
$P=\langle g_0,\ldots,g_4\rangle$. It has index at most five since
$m=n^2g$ and $n$ permutes the generators. Substitution gives
$$
 A=g_0^{-1}g_3^{-1}g_0^{-1}g_4g_3g_1.
$$
To get $B$ replace $g_i$ by $g_{-i}^{-1}$ throughout. Indeed simultaneous
inversion of $m,n$ followed by conjugation by $n^2$ sends the words
$g,n,A$ to $g^{-1},n^{-1},B$. No automorphism of $G$ is assumed.

Use the following 77 common relators in $P$. The indices are modulo
five. Write $N_d(w)=\prod_{t=1}^5 w^{n^{td}}$ in that order. This is
one by expanding $(w n^{-d})^5$ and cyclically shifting the factors.

* $g_i^5$ for each $i$.
* $N_d(g^r)$ for $d=1,2$ and $r=\pm1,\pm2$.
* $N_d(g^r g_l^s)$ for $d,l=1,2$ and $r,s=\pm1,\pm2$.

For $A=g^j$, $j\ne0$, add the five translates of this equation and
enumerate right cosets of $\langle g\rangle$ in $P$. For
$AB^{-1}=g^j$ add the five translates of this equation and of
$[g,A]=[g,B]=1$. The last commutation follows from the first and
$AB^{-1}=g^j$. Use $\langle g,A,B\rangle=\langle g,A\rangle$ as base
subgroup, of order at most 25. Removing initial powers of $g$ from
the two subgroup words does not change it.

The [coset checker](../code/shear/shiftedCosets.mjs) gives these
upper bounds. Each cell lists the number of names and the surviving
cosets. There is no assumption that distinct names denote distinct
cosets.

| Equation | $j=0$ | $j=1$ | $j=-1$ | $j=2$ | $j=-2$ |
|---|---|---|---|---|---|
| $A=g^j$ | immediate | 35254 / 1 | 43 / 1 | 4464 / 1 | 173 / 1 |
| $AB^{-1}=g^j$ | 20599 / 125 | 17640 / 1 | 8481 / 1 | 3206 / 1 | 849 / 1 |

A fresh name represents an actual coset reached along a missing edge.
Subgroup loops force endpoint identifications at the base. Cyclic
reduction uses only $g_i^5=1$ and conjugation of relators. An edge
is deduced at the sole gap in a relator, and a completed path forces
equality of endpoints. Identifications propagate through both edge
directions. Induction on these steps gives a well-defined map from
surviving names onto the actual cosets once the table is complete.
The checker also tests all relators, inverse edges and subgroup loops
on the completed table. Checking just the resulting permutations
would not prove an upper bound.

Thus all nine scans force finiteness. In the four first-row scans
$P=\langle g\rangle$ is cyclic and normal. In fact whenever $j\ne0$
in either row, $g^j\in G'$ and $G$ is a finite 5-group generated by
$n,g$. It is cyclic by the Frattini argument, hence $g=1$.
When $AB^{-1}=1$, finiteness gives $AB=1$ by S66, hence $A=1$.
Finally $A=1$ is precisely $[m,m_1]=1$, and this makes $B=1$ by
conjugation. In an infinite pair $g=1$ is impossible since then
$m=n^2$, and $A=1$ is impossible by adjacency.

## S68. A collision test under one inner equation

Assume only $I=1$. For $i,j,k\in\mathbf F_5$ set
$$
 T(i,j,k)=(A^i g^k B^j,\ B^i g^{-k} A^j).
$$
Then
$$
 \#\operatorname{im} T
 \begin{cases}
 \le 25 &\text{if }S=1,\\
 =125 &\text{if }S\ne1.
 \end{cases}
$$
In particular **any one** of the 7,750 comparisons between distinct
triples suffices if both coordinates agree. This is a test for a pair
subject to $I$, not an unconditional test on two free generators.

If $S=1$ then $B=A^{-1}$ by S66 and $T$ depends only on $i-j,k$.
Suppose $S\ne1$, so the pair is infinite and $g,A$ are independent
by S67. Given a collision write $d=i-i'$, $e=j-j'$, $h=k-k'$.
Cancellation, using only $[A,g]=1$, gives
$$
             A^d g^h=B^{-e},\qquad B^d=A^{-e}g^h.
$$
If either $d$ or $e$ vanishes then both equations give $d=e=h=0$.
Otherwise comparing the two expressions for $B^{-ed}$ gives
$$
                 A^{d^2-e^2}g^{h(d+e)}=1.
$$
Hence $d=\pm e$. For $d=e$ we get $h=0$ and $A=B^{-1}$, contrary
to S66. For $d=-e$ we get $B^d=A^d g^h$ and hence
$AB^{-1}\in\langle g\rangle$, contrary to S67. This proves injectivity
without assuming $B$ commutes with $g$.

### A single coordinate in the universal quotients

Suppose simultaneous inversion of the two generators induces an
automorphism. This holds in the universal exponent-five quotient
by $I(m,n),I(m^{-1},n^{-1})$ and in the quotient by all eight S65
relators, since simultaneous inversion permutes each family.
Compose it with conjugation by $n^2$ to obtain an involution $\sigma$.
It takes $n,g$ to their inverses and interchanges $A,B$.
Thus the second coordinate is the image of the first. In these
quotients **one equality of first coordinates** suffices. To prove
a universal implication it suffices to prove such an equality in
the corresponding universal quotient. Individual quotients need
not inherit the involution.

There is also a fixed-point version. For either universal quotient
$Q$, let $K$ be its finite residual and put
$$
             D=AB^{-1},\qquad P=D^2 A .
$$
Here $A,B$ both commute with $g$, since $[A,g]=1$ and $\sigma$ is
available. We have $\sigma(D)=D^{-1}$ and
$\sigma(P)=D^{-2}B=D^{-3}A=P$. Also $P=1$ exactly when $AB=1$.
Indeed $P=1$ gives $A=D^{-2}$ and $B=D^{-3}$, and the converse
follows by substitution. By S66 this puts $P$ in $K$, and imposing
$P=1$ gives a finite quotient. In particular
$$
 Q\text{ finite}\quad\Longleftrightarrow\quad
 C_K(g)\cap\operatorname{Fix}(\sigma)=1.
$$
Even the single element $P$ in this intersection normally generates
$K$ **inside $K$**, by [JI.single_relation](../Burnside5/Core/JIWord.lean)
since $Q$ is finitely generated of exponent dividing five and $K$
has finite index.

### Five conjugates give 621 probes

Assume both $I(m,n)=1$ and $I(m^{-1},n^{-1})=1$, without needing
an automorphism. Then $A$ and $B$ centralize $g$. Take $(1,1)$ once
and for every nonzero triple $(i,j,k)$ take
$
 \big((A^i g^k B^j)^{n^r},\ (B^i g^{-k} A^j)^{n^{-r}}\big),
 \qquad 0\le r<5.
$
There are $1+5(125-1)=621$ distinct outputs if $G$ is infinite and
at most $1+5(25-1)=121$ if finite. In a quotient with $\sigma$ the
second entry is again redundant.

Indeed each row with $r$ fixed is injective for an infinite pair.
If two different rows meet, the common first entry centralizes both
$g^{n^r}$ and $g^{n^s}$. These are adjacent conjugates under the
shift $n^{s-r}$, which together with $g^{n^r}$ generates $G$.
By [Triple.central_core](../Burnside5/Core/TripleCentral.lean) the
entry has finite conjugacy class. The same applies to the second
entry with the negative shifts. The two entries generate a finite
normal subgroup after taking all conjugates. Indeed this subgroup
is finitely generated with centre of finite index and bounded exponent,
so its centre is also finitely generated and finite. In the quotient
by this finite normal subgroup the pair is still infinite, but the
nonzero triple meets the identity there, a contradiction. The finite
bound follows by counting the at most 24 nonidentity values in each row.

### What would finish this route

It would suffice to find an actual first-coordinate collision in
the eight-equation quotient, or to show that the displayed fixed
subgroup has trivial image in some nontrivial quotient of $K$ under
the assumption $K\ne1$. No such collision or quotient is known here.
Either result would rule out the infinite adjacent pair needed by
the independent first-edge law. The marked S4 question would remain.

## Replay and scope

From the repository root run

~~~sh
node research/burnside-5/code/shear/shiftedCosets.mjs
node research/burnside-5/code/shear/shiftedRows.mjs
scripts/packages.sh research/burnside-5
(cd research/burnside-5 && lake env lean -j1 -DwarningAsError=true code/shear/Shifted.lean)
~~~

The first program uses only the displayed ordinary relators.
The second uses the same finite presentation as S60 and runs the
S60 checks on import. The [local Lean file](../code/shear/Shifted.lean)
checks the change of marking, simultaneous inversion, centralization,
the two product expressions, the adjacent equality for $A$ and the
row spelling. It prints nine axiom reports. The coset deductions,
finite-image argument and collision theorem are outside this file.
