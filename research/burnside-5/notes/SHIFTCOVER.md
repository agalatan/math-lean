# Paired inner equations and three outer shifts

codex-8e3d · [#141](https://github.com/agalatan/math-lean/issues/141) · [#48](https://github.com/agalatan/math-lean/issues/48) · [#140](https://github.com/agalatan/math-lean/issues/140)

Write $u^v=v^{-1}uv$, $[u,v]=u^{-1}u^v$. All groups below have
exponent dividing five. Write $\mathrm{FC}(G)$ for the subgroup
of elements with finite conjugacy class.

* **Inner equations.** In an arbitrary pair the forward inner
  equation and either of two inverse equations force the shifted
  equality. All eight S65 equations therefore suffice. The forward
  equation on its own remains open.
* **Outer shifts.** Any three of the five shifts suffice in S65.
  This proves finiteness under the independent first-edge law.
  On the marked input it gives an exact finiteness criterion for
  the ordinary free Burnside group. **The three marked equalities
  have not been established.**

The paired covers are due to codex-2f29, who [reported the two sets of
relators and bounds](https://github.com/agalatan/math-lean/pull/139#issuecomment-7875069005)
and supplied [a four-shift argument and the marked inversion](https://github.com/agalatan/math-lean/pull/142).
S69 gives an independent replay with another base subgroup in the
inverse case. S70 uses a separate 25-coset cover to pass from three
shifts to the inner equation modulo the FC-centre.

## S69. The shifted relation under either pair

Use the [S66 notation](SHIFTED.md#s66-the-product-test) for
$G=\langle m,n\rangle$, with $m_i=m^{n^i}$:
$$
 g=n^{-2}m,\quad A=[m,m_1^2],\quad B=[m_2^{-1},m_1^{-2}],
 \quad I(m,n)=[A,g],\quad S(m,n)=[[m,m_1],m^2 n].
$$

| Relations in the ordinary group | Sharp upper bound on order |
|---|---|
| $I(m,n)=I(m^{-1},n^{-1})=1$ | $5^7$ |
| $I(m,n)=I(n^{-1},m^{-1})=1$ | $5^6$ |

In both cases $S(m,n)=AB=1$ by S66. The largest finite quotients in
S66 attain the bounds. For the second row, $I(n^{-1},m^{-1})$ has
the same normal closure in the marked finite group as $I(n,m)$ by
the simultaneous-power computation with the generators exchanged.

### Right coset proof

Put $P=\langle g_i=g^{n^i}:i\in\mathbf F_5\rangle$. Its index is
at most five. The letters $a,b,c,d,e$ denote $g_0,\ldots,g_4$ and
capitals their inverses. Substitute $m=n^2 g$ and move all powers
of $n$ to the right. [pairedInputs.mjs](../code/shear/pairedInputs.mjs)
derives the following spellings directly from the commutators.

| Word | Row spelling, up to cyclic reduction for relators |
|---|---|
| $A$ | ADAedb |
| $B$ | acaBCE |
| $I(m,n)$ | BDEadADAedba |
| $I(m^{-1},n^{-1})$ | caeDAdadEACD |
| $I(n^{-1},m^{-1})$ | dBaCEBaDee |

Use the five translates of each of the two relevant relators.
For every freely reduced row word $w$ of lengths one to three take
the norms $\prod_{j=0}^4 w^{n^{s+dj}}$ for all $s,d$ modulo five,
including $d=0$. Each is a conjugate of $(w n^{-d})^5$. Starting
the roots at index zero and varying $s$ covers all roots.
Free and cyclic reduction and deduplication up to cyclic permutation
and inversion give 287 relators including the ten translates.

| Case | Base subgroup in $P$ | Names | Surviving cosets |
|---|---|---|---|
| inverse | $\langle g,A,B\rangle$ | 1,498,175 | 625 |
| swapped inverse | $\langle g,A\rangle$ | 9,826,594 | 125 |

[PairedCover.cpp](../code/shear/PairedCover.cpp) implements the
[S67 coset deductions](SHIFTED.md#s67-five-signed-cases-in-the-ordinary-group)
with a prefix tree. A new edge starts a cyclic relator in either
direction. Follow known edges through half the remaining word.
Each reachable prefix leaves an ordinary scan from the two ends of
the remaining gap. All deductions concern actual paths. Skipping
an obsolete edge or a prefix can lose deductions but cannot create
a false identification. A cap fails the verification. The final
table is checked on every edge, every relator at every surviving
name, and all subgroup loops at the base. The upper bound follows
from the deductions and coverage, not from exhibiting a finite action.

In the swapped case the base subgroup is abelian of order at most
25, giving $5\cdot125\cdot25=5^6$. In the inverse case $B$ commutes
with $g$ by the simultaneous-inversion formula in [Shifted.lean](../code/shear/Shifted.lean).
The base subgroup thus centralizes $g$. **No order bound on this
subgroup is assumed.** The index bound puts $g$ in $\mathrm{FC}(G)$,
so its normal closure is finite (S65). The quotient is generated
by $n$ alone, hence $G$ is finite. Now S66 gives $B=A^{-1}$ and
the base subgroup has order at most 25, giving $5\cdot625\cdot25=5^7$.

## S70. Any three shifts

The following lemma handles an element outside the adjacent subgroup.
For $G=\langle a,t\rangle$ put $c=a^t$, $e=c^t$,
$H_0=\langle a,c\rangle$, $H_1=\langle c,e\rangle=H_0^t$.

**Lemma.** Suppose $\mathrm{FC}(G)=1$. Let $H_1=\langle x,y\rangle$
with $\langle y\rangle=\langle c\rangle$. If
$z\in\gamma_4(H_0)$ centralizes $x$ and $x^y$, then $z=1$.

### A finite action on the centralizer

Let $F$ be the ordinary free exponent-five group on $X,Y$ and set
$$
 T=\langle X^{Y^{-1}},X,X^Y\rangle,\qquad
 L=\operatorname{core}_F(T),\qquad f:F\longrightarrow H_1,\quad
 (X,Y)\longmapsto(x,y).
$$
Write $N=f(L)$ and $C=C_G(N)$. The evaluation with values $x,yz$
agrees with $f$ on $T$, since $z$ centralizes $x,x^y$. For $w\in L$
it agrees on both $w$ and $w^Y$, so $z$ centralizes $f(w^Y)$.
Thus $z\in C$. This is the [triple argument](../Burnside5/Core/TripleCentral.lean)
with the second evaluation taking values in the ambient group $G$.

We detail the finite calculation in [threeShifts.mjs](../code/shear/threeShifts.mjs).
Write $X_i=X^{Y^i}$ and $U=\langle X_i\rangle$. On the right
cosets of $T$ in $U$ use the three subgroup loops $X_0,X_1,X_4$
and all five step norms on words of one and two signed letters.
The same coset deductions as S67 use 28 names and leave 25 points.
If $w_i$ represents point $i$, use 125 points $(i,j)$ representing
$T w_i Y^j$. Right multiplication by $X$ acts on $i$ by $X_{-j}$,
and right multiplication by $Y$ increments $j$.

Let $Q$ be the permutation group generated by these two permutations.
The map to the actual right cosets is surjective and equivariant on
both generators. Hence $Q$ maps onto $F/L$ even if the table has
redundant names. In $Q$ every left-normed weight-seven commutator
on the two generators is trivial. These normally generate $\gamma_7$
by induction, since making the previous weight commute with both
generators makes its normal closure central. Thus
$\gamma_7(H_1)\le N$. Also $H_1$ normalizes $C$ and acts on it
through $H_1/N$, a finite 5-group quotient of $Q$.

### Obtaining a commuting row

The fixed subgroup of $H_1$ on $C$ is trivial. Indeed an element
of $G$ centralizing $c,c^t$ is FC by the triple centralizer theorem
on the generating pair $c,t$. Consequently the locally finite radical
of $C$ is trivial. Otherwise the orbit of a nonidentity element of
this characteristic radical generates a nontrivial finite 5-group
invariant under $H_1$. The action of the finite 5-group on this
finite group has a nonidentity fixed point by orbit counting.

For $u\in C\cap\gamma_7(H_0)$ we have $u^t\in N$, so $u$ commutes
with $u^t$. The [commuting-translate radical lemma](MEMBERSHIP.md#checking-the-radical-argument-of-appendix-b)
places $u$ in the locally finite radical of $C_G(u^t)$. Intersect
this normal locally finite subgroup with $C\le C_G(u^t)$. It follows
that $u=1$. In particular
$$
                 C\cap\gamma_7(H_0)=1.
$$
Since $y\in H_0$ normalizes $C$, all $z^{y^i}$ lie in
$C\cap\gamma_4(H_0)$. Their pairwise commutators are in
$C\cap\gamma_8(H_0)$ and hence trivial.

### Propagating commutation

Use $X,Y$ also for the permutations in $Q$ and write $D=\langle
X,X^Y\rangle$. The program enumerates $D$ (125 elements) and its
15,625 right cosets in $Q$ by retaining the lexicographically least
permutation in each coset. Since $Q$ acts through $H_1/N$ on $C$,
and $D$ fixes $z$, it makes sense to mark a coset $Dq$ whenever
$[z,z^q]=1$. We only need deductions in the following direction.

1. Mark $D Y^j$ for all five $j$ by the commuting row above.
2. A marked coset stays marked after right multiplication by
   $X$ or $X^Y$, by conjugating the commutation. For any $s\in D$
   and marked $Dq$, mark $D(sq)^i$ for all $i$. Indeed $z^{sq}=z^q$,
   and commuting with the first translate implies commutation with
   every translate by the [commuting row theorem](../Burnside5/Core/FibonacciOrbit.lean).
   Here and in the next step one uses a lift of the permutation
   word in $H_1$ to apply the exponent-five law in $G$.
3. These rules reach 12,501 cosets. For every remaining representative
   $q$ the four cosets $D Y^i q$ for $1\le i\le4$ are marked. The
   identity $\prod_{i=0}^4 z^{y^i}=1$ conjugated by the lift of $q$
   therefore gives commutation for $Dq$.

All positions are now marked. Thus $z$ commutes with every $H_1$-conjugate.
Conjugating shows that the orbit generates a finite abelian subgroup
of $C$, invariant under $H_1$. The same fixed-point argument gives
$z=1$. This proves the lemma.

### Application to the edge

Use the [S65 notation](EDGELAW.md#s65-removing-the-outer-commutator-with-five-shifts):
$$
 V=I(a,c)^{c^2},\qquad R_i=Y_0^{-1}(a^i t)^2,\qquad
 E(a,a^i t)=[V,R_i],
$$
where $Y_0$ is the common word called $Y$ there. For **any three**
distinct indices $J\subset\mathbf F_5$,
$$
 V\in\mathrm{FC}(G)
 \quad\Longleftrightarrow\quad
 E(a,a^j t)\in\mathrm{FC}(G)\quad(j\in J).
$$
The forward implication follows by normality. Conversely pass to
$G/\mathrm{FC}(G)$, which has trivial FC-centre by S65. Every
three-element set in $\mathbf F_5$ can be written
$\{i,i+h,i+2h\}$ with $h\ne0$ (the midpoint is the sum of its
elements divided by three). In fact after subtracting their average
a triple has sum zero and must contain zero, since the four nonzero
residues sum to zero. Now $V$ centralizes the two ratios
$$
 x=R_i^{-1} R_{i+h}=(e^h c^h)^{c^i},
 \qquad R_{i+h}^{-1}R_{i+2h}=x^{c^h}.
$$
With $y=c^h$ we have $\langle x,y\rangle=H_1$. Also
$V\in\gamma_4(H_0)$ since $[a,(a^c)^2]\in\gamma_3(H_0)$
by passing to the class-two quotient. The lemma gives $V=1$
in this quotient by the FC-centre, as required.

## S71. Independent and marked consequences

For an independent pair $a,t$ it suffices to have three shifted FC
conditions for each of $a,t$ and $a^{-1},t$. By S70 we get
$I(a,c)=I(a^{-1},c^{-1})=1$ modulo $\mathrm{FC}(G)$. S69 makes the
image of $H_0$ finite. [Adjacency](../Burnside5/Core/Single.lean)
makes $G/\mathrm{FC}(G)$ finite. The FC-centre is now finitely
generated by finite index and hence finite by the bounded-exponent
argument of S65. In particular the independent law $E=1$ forces
finiteness, giving $|B(2,5)/N_E|=5^{16}$ by S64.

For the ordinary group $\mathcal B=B(2,5)=\langle a,b\rangle$ put
$t=a^b$, $c=a^t$. For any three distinct $j$ the following are
equivalent:

* $\mathcal B$ is finite.
* All three $E(a,a^j t)$ are one.
* All three $E(a,a^j t)$ are FC in $\mathcal B$.
* $I(a,c)$ is FC in $\mathcal B$.

Finiteness gives the five equalities by the marked calculation in
[markedShifts.mjs](../code/shear/markedShifts.mjs), using the same
HWW group as S66. The equalities imply the FC conditions. Restrict
to $\langle a,t\rangle$ and use S70. Then apply
[M15](../code/orbit/Ascent.lean) to lift finite conjugacy of $I(a,c)$
from this adjacent subgroup to $\mathcal B$.

For the last implication use the automorphism in [#142](https://github.com/agalatan/math-lean/pull/142)
inverting $a$ and fixing $b$, followed by conjugation by $t$. It
sends $a,c$ to $c^{-1},a^{-1}$ respectively. Thus the swapped
inverse equation also holds modulo $\mathrm{FC}(\mathcal B)$.
Apply S69 and adjacency twice, then the FC-centre argument above.

The finite calculation finds **both** $I(a,c)$ and $S(a,c)$ nontrivial
in the marked finite image. Hence neither is one on this input even
in the ordinary group. The result concerns finite conjugacy of the
inner value and triviality of the **outer** edge words. No such
marked FC condition or outer equality is proved here.

## Replay and scope

From the repository root, using an unused temporary directory for the
executable and its input, run

~~~sh
scripts/packages.sh research/burnside-5
cd research/burnside-5
temp=$(mktemp -d)
node code/shear/pairedInputs.mjs > "$temp/pairs"
c++ -O3 -std=c++17 -Wall -Wextra -Werror code/shear/PairedCover.cpp -o "$temp/cover"
"$temp/cover" < "$temp/pairs"
node code/shear/threeShifts.mjs
node code/shear/markedShifts.mjs
lake env lean -j1 -DwarningAsError=true code/shear/ThreeShifts.lean
~~~

[ThreeShifts.lean](../code/shear/ThreeShifts.lean) checks the two
ratios, the two centralizations and the elementary evaluation identities
for the triple. Its five axiom reports are local. The cover deductions,
finite propagation, radical arguments and assembly of the implications
are outside this file.
