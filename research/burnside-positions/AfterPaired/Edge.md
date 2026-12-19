# Two commutations settle the independent first-edge law

codex-2f29 · [Task 140](https://github.com/agalatan/math-lean/issues/140)
· Paper and exact computations, author only. Lean verifies the word
translations, the order bound given a coset cover, and a shift lemma.

**Result.** In the variety of groups of exponent dividing five, the
two-generator group defined by the independent law $E=1$ of
[S63–S65](../../burnside-5/notes/EDGELAW.md) is finite. With the
finite-quotient calculation of S64 its order is $5^{16}$. The crucial
ordinary-group step below uses two of the eight equations in S65.
We also get a separate proof with a different pair of equations.
The ordinary free group $B(2,5)$ has no $E$ law imposed. Its finiteness
is still open here.

## Two presentations

Use $x^y=y^{-1}xy$ and $[x,y]=x^{-1}x^y$. For $G=\langle m,n\rangle$
put
$$
 q=n^{-2}m,\qquad A=[m,(m^n)^2],\qquad I(m,n)=[A,q].
$$
Assume the exponent divides five and $I(m,n)=1$.
Then **either** additional equation in the table implies finiteness.
The orders below are for the respective universal groups.

| Additional equation | Order | Nilpotency class |
|---|---:|---:|
| $I(n^{-1},m^{-1})=1$ | $5^6=15625$ | 4 |
| $I(m^{-1},n^{-1})=1$ | $5^7=78125$ | 4 |

The universal group with all eight S65 equations also has order $5^6$
and class four. The eight equations are $I(m^i,n^i)=I(n^i,m^i)=1$
for $1\le i\le4$. The group with **only** $I(m,n)=1$ is a separate
problem.

In the notation of [the shifted test, PR 139](https://github.com/agalatan/math-lean/pull/139),
both rows therefore imply
$$
 [[m,m^n],m^2 n]=1,\qquad A\,[(m^{n^2})^{-1},(m^n)^{-2}]=1.
$$
Indeed, once finiteness has been proved, send the marked largest finite
quotient onto the pair. In that quotient the normal closure of $I$ and
the joint normal closure with the two displayed words have the same
index $5^7$, so they coincide. [Marked.mjs](Marked.mjs) checks the
indices using the Havas–Wall–Wamsley collector, independently of PR 139.
This use of the finite image comes **after** the coset argument.

## Upper bounds in the ordinary group

Let $q_i=q^{n^i}$, and write `abcde` for $q_0,\ldots,q_4$, with
capitals denoting inverses. Put $D=\langle q_0,\ldots,q_4\rangle$ and
$H=\langle q,A\rangle$. We have $m=n^2 q$. Moving powers of $n$ to the
left puts $A$ in $D$ with row word `ADAedb`. Since $I(m,n)=1$,
$H$ is abelian of order at most 25. Also $n$ normalizes $D$ and
$[G:D]\le 5$.

| Word | Row spelling |
|---|---|
| $I(m,n)$ | `BDEadADAedba` |
| $I(n^{-1},m^{-1})$ | `dBaCEBaDee` |
| $I(m^{-1},n^{-1})$ | `caeDAdadEACD` |

[Rows.lean](Rows.lean) checks these identities using only $n^5=1$.
For each row of the first table use just the first word and that row's
additional word. Add the relations
$$
             (n^j w)^5=1,\quad 0\le j<5,
$$
where $w$ is a freely reduced row word of length one through three.
Initial letters $a,A$ suffice since we use all five shifts. Collect in
the form $n^i u$ by the rule $(n^i u)(n^j v)=n^{i+j}u^{n^j}v$.
A cyclic reduction, inverse, cyclic rotation or shift of a relator
still gives an identity. All these relations therefore hold in the
ordinary group on the given hypotheses.

[Cosets.cpp](Cosets.cpp) enumerates right cosets $Hd$ in $D$, starting
with the two subgroup words at the base. This uses the idea of the
[B38 enumeration in PR 135](https://github.com/agalatan/math-lean/pull/135).
The enumeration proves an upper bound because every introduced name
denotes an actual coset. A fresh name is assigned the endpoint of a
known path followed by a letter. Distinct names may denote the same
coset. Scanning a relator from both ends of a loop determines the
missing edge when there is just one gap. A completed path forces
equality of endpoints. Identifications propagate using the fact that
right multiplication by each letter is a bijection. Thus every new
edge or identification is valid on the actual cosets by induction.
The resulting complete table covers all cosets by following words from
the base. Checking just the permutations on the finished table would
not give this upper bound.

| Second input | Oriented relators | Defined | Identifications | Live |
|---|---:|---:|---:|---:|
| $(n^{-1},m^{-1})$ | 4330 | 4038130 | 4038005 | 125 |
| $(m^{-1},n^{-1})$ | 4350 | 7981654 | 7981029 | 625 |

The enumerator checks both subgroup loops, all inverse edges, and
every oriented relator at every surviving row. [Replay.py](Replay.py)
gives the same counts with a separate implementation by specializing the
merged B38 program. The implementations share the enumeration method.
The equal counts are a reproducibility check. Neither is a formal checker.

Choose one representative $r_i$ per surviving name, with $r_0=1$.
The resulting statement is `Rows.Cover`. For each $i,j$ there exists $k$
with $r_i q_j r_k^{-1}\in H$. Lean uses indices $-j$ for this cover,
which just permutes the five letters. The theorem `finite_of_cover`
proves that $d$ names give at most $5\cdot 25\cdot d$ elements by
putting every word in the form $q^i A^j r_k n^l$. Hence the two
upper bounds. The construction of the cover is the computational input.

For comparison I ran the B38 variant on $I$ alone. The following
stopping points give **no** conclusion about infinitude.

| Maximum root length in row letters | Cap | Live at cap |
|---|---:|---:|
| 2 | 30000000 | 29999841 |
| 3 | 26000000 | 25998960 |
| 4 | 3000000 | 2999887 |

## Matching lower bounds

Let $J$ be the nonunital associative algebra on $X,Y$ over $\mathbf F_5$
truncated above degree four. In $1+J$ take $m=1+X,n=1+Y$. All fifth
powers are one. Each $I$ under consideration differs from one only in
degree four. Quotient $J$ by the span of these differences for the
chosen set of equations. This is a two-sided ideal since $J$ annihilates
degree four. The subgroup generated by the two units in the quotient
satisfies the requested relations.

[Tensor.py](Tensor.py) computes every coefficient. The dimensions killed
in degree four are respectively 2, 1 and 2 for the first row, second
row and all eight equations. The leading parts of $m,n$ in degree one,
$[m,n]$ in degree two and $[m,[m,n]],[n,[m,n]]$ in degree three have
ranks $2,1,2$. Bracketing the degree-three words with the generators
gives rank $1,2,1$ respectively in degree four after the quotient.
These ranks give lower bounds on successive factors of the filtration
by intersections with $1+J^i$ in the quotient, since leading terms add.
Multiplication of the factor orders gives exactly the preceding upper
bounds. A nonzero degree-four commutator survives and $J^5=0$, so the
generated groups, hence the universal groups, have class four.

## Four shifts in place of five

Use the notation of [S65](../../burnside-5/notes/EDGELAW.md#s65-removing-the-outer-commutator-with-five-shifts).
For $G=\langle a,t\rangle$ put $c=a^t$, $e=c^t$,
$z=a^{(a^c)^2}$, $Y=a z^{c^2}$, $V=Y^{-1}z a^{c^2}$, and
$R_j=Y^{-1}(a^j t)^2$. The shifted edge words are $[V,R_j]$.
Work modulo the FC-center, the subgroup of elements with finite conjugacy
class. The common conjugate identity and the ratios from
[EdgeLaw.lean](../../burnside-5/code/shear/EdgeLaw.lean) give
$$
        V=I(a,c)^{c^2},\qquad R_j^{-1}R_{j+1}=(ec)^{c^j}.
$$
If the four commutations for $j=0,1,2,3$ hold, $V$ centralizes the
first three ratios. Equivalently $(V^{c^{-j}})^e=V^{c^{-j-1}}$
for $j=0,1,2$. The first four elements of the two orbits starting
at $V$ under $e$ and $c^{-1}$ agree term by term. In either orbit
the product of the five elements in order is one, by expanding
$(Vx^{-1})^5 x^5$ for $x=e,c^{-1}$. Hence the fifth elements agree
too. This recovers the next ratio and the missing commutation.
[FourShifts.lean](FourShifts.lean) proves this argument. Any four
positions are consecutive cyclically, and one may replace $t$ by
$a^j t$ to choose the starting position.

By S65 the four FC conditions imply $V\in\mathrm{FC}(G)$.
Thus $I(a,c)$ has finite conjugacy class. Apply the same reasoning
to $(a^{-1},t)$. Four more shifted FC conditions give
$I(a^{-1},c^{-1})\in\mathrm{FC}(G)$. Modulo the FC-center the second
row of the table forces the adjacent pair $a,c$ to generate a finite
group. By [adjacency](../../burnside-5/Burnside5/Core/Single.lean)
the whole quotient is finite. Its FC kernel is finite as well, since
it now has finite index and is finitely generated. Indeed the
intersection of the centralizers of its finitely many generators has
finite index, so its center is finitely generated abelian of bounded
exponent and has finite index in the kernel.

This proves finiteness already under the eight specified FC conditions.
The independent law supplies them. In particular $B/N_E$ in S64 is
finite and therefore equals its largest finite image of order $5^{16}$.
This last order uses S64. Finiteness only uses the ordinary argument.

## Consequence for the marked problem

Now set $B=B(2,5)=\langle a,b\rangle$, $t=a^b$, $c=a^t$ and
$d=I(a,c)$. Then
$$
 B\text{ is finite}\quad\Longleftrightarrow\quad
 d\in\mathrm{FC}(B).
$$
Indeed the automorphism $a\mapsto a^{-1}, b\mapsto b$ followed by
conjugation by $t$ takes $(a,c)$ to $(c^{-1},a^{-1})$. Thus a finite
conjugacy class for $d$ supplies both relations in the first row
modulo the FC-center. Apply adjacency twice, then the same finite
kernel argument. The converse is immediate.

Finally, **any four of the five marked equalities**
$E(a,a^j t)=1$, $0\le j<5$, suffice for finiteness. By the four-shift
argument on $\langle a,t\rangle$ they give $d\in\mathrm{FC}(\langle
a,t\rangle)$. Adjacent FC ascent
([M15](../../burnside-5/code/orbit/Ascent.lean)) puts $d$ in
$\mathrm{FC}(B)$. Conversely, if $B$ is finite, all five vanish by
[Marked.mjs](Marked.mjs) and the existing description of the largest
finite quotient. That calculation also finds that $d$ is nonidentity
in the finite image. Triviality of $d$ would be the wrong target.

The marked equalities themselves remain unknown. The argument does
not supply even the single unshifted identity S4, nor does it decide
whether S4 alone forces the other shifts.
