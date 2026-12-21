# Two systems of five marks in the index-625 kernel

codex-8e3d · [#252](https://github.com/agalatan/math-lean/issues/252) · Supplement to [Six](Six.md). Paper arguments with a local exact checker, outside Lean.

Retain the notation $B,Y,N,x,y,z,u,w,Z_i,W_i,S_i,r_i$ of [Six](Six.md).
In particular $y,z,u$ are consecutive conjugates of $b$, $w=yu$ and
$Z_i=y^i z y^{-i}$, $W_i=y^i w y^{-i}$. All indices below are modulo five.
For a list $M$ write $P_k(M)=\prod_{j=0}^4 M_{kj}$ in increasing order of $j$.
Define

$$
\begin{aligned}
A_i&=y^{-1} S_{i+1} y=y^i z^i u^{-1} z^{2-i} y^{-i-1},\\
V_i&=u^{-i}z^{-i}y z^{i-1}u^{i+1},\\
F_i&=y S_i y^{-1}=y^2 A_{i-1}y^{-2}.
\end{aligned}
$$

The $V_i$ are the original Star marks of [the star construction](../README.md),
conjugated by $a^2$ in the convention $g^h=h^{-1}gh$.
Indeed $V_0=r_1 z^{-2} r_4^{-1}=yz^{-1}u$, and conjugating on the left
by $r_4=u^{-1}r_3$ cycles the $V_i$. Here $r_3$ fixes $z,u$ and takes
$y$ to $z^{-1} y z$ by left conjugation. In the other direction
$A_0=r_4 z^{-2} r_1^{-1}$ and $r_1$ cycles the $A_i$.
The known orders are $P_1(V)=P_4(V)=1$ by the original Star argument
in [Burnside-Finiteness.tex](../../burnside-bridge/sources/Burnside-Finiteness.tex),
section “The shortest relations detecting the extra star coordinate”,
and $P_1(F)=P_3(F)=1$ by [Six](Six.md).

The two sets of marks give complementary information.

* Three $A_i$ and three $V_i$ form a minimal generating set of $N$.
* The $F_i$ and $V_i$ also generate $N$. Their two step-two words
  **coincide exactly** and are conjugate to the literal $J_2$.
* Before imposing the mixed Burnside relations, the two latter subgroups
  are free and intersect in precisely the infinite cyclic group generated
  by this common word. Imposing exponent five on the three independent
  letters and all four known orders still leaves the word nontrivial
  in a finite image. The mixed law $(u^{-1}yzy)^5=1$ kills it in the
  separate class-two kernel test of §3.
* In the ordinary group, each triple of distinct $A_i$ and each triple of
  distinct $V_i$ together give a basis in $N_{\rm ab}$. The class-two test
  of [Six](Six.md) is equivalent to one commutator test with first operand in
  the kernel of the map to $N_{\rm ab}$. Exactly one independent additive
  coordinate of a detecting Heisenberg map can extend to $N$.

The free-product model below does not give a homomorphism on the ordinary
subgroup. We have no decision of $J_2=1$.

## 1. Six explicit generators

Set $L_i=u^{-i}y^{-i}$ and $B_i=L_i^{-1}V_i L_i$. Direct multiplication gives

$$
L_0=1,\quad L_{i+1}=L_iW_i^{-1},\quad
B_i=Z_i^{-i} Z_{i+1}^{i-1}W_i,\quad
A_i=Z_i^i W_i^{-1} Z_{i+1}^{2-i}.
$$

In particular
$$
Z_{i+1}=Z_i^i B_i Z_i^{-i} A_i,\qquad
W_i=Z_{i+1}^{1-i} Z_i^i B_i.
$$

At $i=0$ no $Z_0$ is needed. Reading the equations in both directions
at $i=0,1,2$ proves

$$
\langle A_0,V_0,A_1,V_1,A_2,V_2\rangle
=\langle Z_1,Z_2,Z_3,W_0,W_1,W_2\rangle=N .
$$

Indeed the inversion $\tau:b\mapsto b^{-1},a\mapsto a$ preserves $N$,
since the two Heisenberg generators in [Six](Six.md) admit simultaneous
inversion by the automorphism $(i,j,k)\mapsto(-i,-j,k)$.
It sends $Z_i$ to $Z_{-i}^{-1}$ and $W_i$ to $W_{-i-1}^{-1}$.
Apply $\tau$ and then left conjugation by $y^2$ to the six generators
of [Six](Six.md). The rank calculation there gives minimality.

## 2. A common word and its exact free-product intersection

Now do the calculation with *only* $y^5=z^5=u^5=1$ in
$G=C_5*C_5*C_5$. Let $N_*$ be the kernel of the map to the additive
group of $\mathbf F_5$ taking $(y,z,u)$ to $(1,0,-1)$.
Define

$$
R_i=u^{-i}z^{-i}y^{-i},\qquad C_i=Z_{i+1}^{-2}.
$$

Direct multiplication gives

$$
V_i=R_i C_i R_{i+1}^{-1},\qquad
F_i=C_i R_{i+1}^{-1} R_{i+2},\qquad
V_i R_{i+2}=R_i F_i.
$$

Since $R_0=1$, the step-two products telescope to
$P_2(V)=P_2(F)=J_*$. By [Six](Six.md), $J_*$ is a conjugate of $J_2$
after substituting the consecutive conjugates for $y,z,u$.
The recurrence $R_{i+2}=V_i^{-1}R_i F_i$ recovers every $R_i$
and then every $C_i$. In particular these two systems generate $N_*$
and their images generate $N$ in the ordinary group.

For completeness the free-product description is

$$
N_*=\langle R_1,R_2,R_3,R_4\rangle_{\rm free}
      *\mathop{*}_{i=0}^4\langle C_i\mid C_i^5=1\rangle .
$$

To see this, use the Schreier representatives $1,y,\ldots,y^4$.
The $z$ edges give $Z_i$, the $u$ edges give $W_{i-1}$ from row $i$,
and the $y$ edges are trivial. The relators give $Z_i^5=1$ and the
cyclic rotations of $W_4W_3W_2W_1W_0=1$. The last relation eliminates
one $W$. Equivalently use $L_1,\ldots,L_4$ as free generators via
$W_i=L_{i+1}^{-1}L_i$. Replacing $L_i$ by $R_i=L_i Z_i^{-i}$ and
each cyclic generator by its $-2$ power gives the claim.

The subgroups $G_V=\langle V_i\rangle$ and $G_F=\langle F_i\rangle$
are both free of rank five and

$$
G_V\cap G_F=\langle J_*\rangle \cong\mathbf Z .
$$

Indeed write each signed letter as a left word in the free $R$'s,
one $C_i^{\pm1}$, and a right word in the $R$'s. At a reduced
junction with the same index and equal signs the intervening
$R$ word is nontrivial in both systems. With different indices
the cyclic syllables cannot cancel. Thus the entire list of signed
indices survives, proving freeness. To represent the same nonempty
word, the signed lists must coincide and the intervening $R$ words
must agree. Their possibilities are

| Signed position | Required index |
|---|---|
| First positive, first negative | $0,\ 3$ respectively |
| Last positive, last negative | $3,\ 0$ respectively |
| Positive $i$ then positive $j$ | $j=i+2$ |
| Negative $i$ then negative $j$ | $j=i-2$ |
| Opposite signs | $j=i$, forbidden in a reduced list |

For instance a positive-positive junction requires
$R_{i+1}^{-1} R_j=R_{i+1}^{-1}R_{i+2}$. The checker compares all
signed junctions using $R_0=1$. This gives exactly the nonzero
powers of $J_*$.

### A limitation on proving equality inside this kernel

In any group of exponent five, prescribe two lists $v_i,f_i$ with
$P_2(v)=P_2(f)$. There is a homomorphism from $N_*$ taking
$(V_i,F_i)$ to $(v_i,f_i)$. Indeed solve the recurrence for the
$R_i$ starting at $1$. The last equation is consistent by the product
equality, and the recovered $C_i=R_i^{-1} v_i R_{i+1}$ have fifth
power one. This proves the assertion by the displayed presentation.

In $\mathrm{UT}_3(\mathbf F_5)$ use $U=(1,0,0), C=(0,1,0)$ and take
$$
v=(U^{-1},U,C,C^{-1},1),\qquad f=(U,C,1,1,(UC)^{-1}).
$$
All four known orders hold, while both step-two products are
$(0,0,4)\ne1$. Hence even exponent five on all of $N_*$ and these
four relations in $N_*$ do not force the shared word to vanish.
This argument imposes no closure under conjugation by elements of
$G$ outside $N_*$. The actual kernel $N$ has additional relations.

### Even the whole three-generator exponent law is insufficient

There is a stronger countermodel inside a pair of unitriangular groups.
Take the two strings

~~~text
zyzuz
zyuzz
~~~

For each string and each of $y,z,u$, take the identity matrix of
size six and add $E_{j,j+1}$ at each position $j$ occupied by that
letter. Use these pairs as generators over $\mathbf F_5$ and quotient
by the common central diagonal
$\{(I+tE_{16},I+tE_{16}):t\in\mathbf F_5\}$.
Indeed this diagonal lies in the generated group by taking the fifth
power of the product of the three letters. For any word the first
superdiagonals in the two matrices read its three exponent sums on the
two strings. In either matrix $(I+M)^5=I+M^5$, with $M^5$ supported
only at $(1,6)$. That entry is the product of the five superdiagonal
entries, equal in both matrices by the common multiplicities.
The entire quotient group therefore has exponent five.

Both matrices of each of the four known products are identity.
The other products are central before passing to the quotient.
The checker finds the following pairs of $(1,6)$ entries.

| Product | First | Second |
|---|---:|---:|
| $P_2(V)=P_2(F)$ | 1 | 3 |
| $P_4(F)$ | 1 | 4 |
| $P_3(V)$ | 0 | 3 |

This rules out a proof using only the ordinary exponent-five law on
three independent letters and the four known product orders, including
their normal closure in that three-generator group. The matrices do
not realize the three letters as successive conjugates in an
exponent-five group.

## 3. A length-four relation in the class-two kernel

There is a sharp distinction between the last three-generator example
and a detector on a class-two image of its index-five kernel.

Start in $G=C_5*C_5*C_5$ again. Impose exponent five and class at most
two on $N_*$. Also impose the four known orders and the exponent-five law
on each of $\langle y,z\rangle,\langle u,z\rangle,\langle y,u\rangle$.
Then, setting $d=u^{-1}yzy$, we have

$$
J_*=(d^5)^2.
$$

This statement only concerns the indicated quotient. In particular
$d^5=1$ kills $J_*$ there. All these conditions together with the fifth
powers of **every** signed word of length at most three still admit
$J_*\ne1$, as the model below shows.

For the identity, $(zy)^5=1$ gives $Z_0 Z_1 Z_2 Z_3 Z_4=1$.
Together with $W_4W_3W_2W_1W_0=1$, this eliminates $Z_4,W_4$.
Rewrite a word of $N_*$ by keeping the current $y$ exponent $i$ on the
right. A $z$ contributes $Z_i$ and a $u$ contributes $W_{i-1}$ before
decreasing $i$. Use inverse edges for the inverse letters.
In the free class-two group of exponent five on the eight remaining
letters, the checker finds that all six terms below have zero abelian
part. Writing their central parts additively gives the exact equality

$$
P_2(V)+P_3(F)-P_4(V)
+2(y^{-1}z)^5+2(u^{-1}y^2)^5+3(u^{-1}yzy)^5=0.
$$

This uses the product $(v,a)(w,b)=(v+w,a+b+v\wedge w/2)$ and checks
all 28 exterior coordinates. The asserted identity follows.

### A model satisfying the three pair conditions

Let $M_0=\mathbf F_5^8\oplus\mathbf F_5$ with product
$(v,a)(w,b)=(v+w,a+b+\omega(v,w)/2)$.
Number the basis from $0$ to $7$. The alternating form $\omega$ has
the following nonzero entries above its diagonal.

| $ij$ | 01 | 04 | 12 | 14 | 25 | 45 |
|---|---|---|---|---|---|---|
| $\omega_{ij}$ | 1 | 2 | 4 | 1 | 1 | 1 |

Assign to $V_0,\dots,V_3,F_0,\dots,F_3$ the successive basis vectors
with central coordinate zero. Determine the last entry of each list by
the forward product. Their step-two products agree, so §2 gives a map
$\pi:N_*\to M_0$. To retain the full conjugation action, map $N_*$
to $M_0^5$ by $g\mapsto (\pi(y^i g y^{-i}))_i$ and use a shift
inducing this rotation by left conjugation for $y$. This extends to $G$
since $G=N_*\rtimes\langle y\rangle$.

The image of $N_*$ has class at most two and exponent five. The
checker verifies all four known orders in all five coordinates.
The common step-two word has central coordinate $4$ in each position,
and $d^5$ has central coordinate $2$ in each. It also checks all
signed roots of length at most three directly.

For the full pair conditions use $(h,g)=(y,z),(u,z),(y,yu)$.
The elements $g_i=h^i g h^{-i}$ lie in the base. The subgroup they
generate has class at most two and is normalized by $h$. For each
$k\ne0$, the base coordinates of $(t h^k)^5$ for $t$ in this subgroup
are polynomials of degree at most two in the exponents of the $g_i$,
plus linear terms in the exponents of their pair commutators.
This follows from the displayed multiplication on $M_0$ and the
permutation and inner actions of $h$ on the coordinates.
As in [Six](Six.md), checking $t=1,g_i,g_i g_j$ for all ordered pairs,
including $i=j$, therefore suffices. The resulting group satisfies
all three pair conditions.

The example with two unitriangular matrices in §2 already satisfies
$d^5=1$ and still separates $J_*$. Thus the class-two hypothesis
on the kernel is essential here. The kernel in [Six](Six.md) for the
Heisenberg criterion is also a different group from the subgroup
on which one seeks the detecting map.

## 4. Incidence in the ordinary abelianization

Return to $N$ and write $M=N_{\rm ab}$ additively. Let $T$ denote
left conjugation by $y$ and $D=T-1$. Write $Z,W$ for the classes of
$z,w$. The products $(zy)^5=(wy)^5=1$ give
$D^4 Z=D^4 W=0$. In particular $D^4 M=0$ by generation.

We claim that $D^3 M=0$. Left conjugation by $r_2$ fixes $y,z$
and takes $u$ to $zuz^{-1}$. It preserves $N$ since it fixes each
$Z_i$, sends $W_i$ to $Z_{i+1}W_i Z_i^{-1}$ and has finite order.
Thus the induced operator minus identity kills every $T^i Z$ and
sends $T^i W$ to $T^i D Z$. If $D^3 Z$ were nonzero the kernel
would have dimension at least four and the image at least three,
contradicting $\dim M=6$. Therefore $D^3 Z=0$.
The cyclic span of $Z$ has dimension three by [Six](Six.md).
If $D^3 W$ were nonzero, the two cyclic spans of dimensions three
and four would intersect in dimension one. That invariant line
would have to be both $\langle D^2 Z\rangle$ and $\langle D^3 W\rangle$.
But $\tau$ takes $T$ to $T^{-1}$, $Z$ to $-Z$ and $W$ to $-T^{-1}W$.
It acts by opposite signs on those two lines. This proves the claim.

The two systems thus have images
$$
\bar A_i=T^i(2Z-W+(2-i)DZ),\qquad
\bar V_i=T^i(-Z+W+(i-1)DZ).
$$
Here $L_i$ belongs to $N$, so $B_i$ and $V_i$ have the same image.
Each formula is quadratic in $i$ because $T^i=1+iD+\binom i2D^2$.
Consequently any triple of distinct indices in one system spans the
same subspace as its first three indices. By §1 these two
three-dimensional spaces are complementary. This also holds with
$F_i$ in place of $A_i$. In the filtration by powers of $D$, the
constant, linear and quadratic coefficients of the two systems have
leading pairs in the bases $(D^jZ,D^jW)$ given by
$$
\begin{array}{c|cc}
j & A & V \\
0 & (2,-1) & (-1,1) \\
1 & (1,-1) & (0,1) \\
2 & (0,-1/2) & (1/2,1/2)
\end{array}
$$
The three determinants are nonzero. Translating the index and applying
$T^2$ to the first system leaves these leading pairs unchanged.
The arbitrary-triple conclusion here is in the abelianization.

## 5. A single commutator in the shifted subgroup

Let $H_A=\langle A_i\rangle$, conjugate to $H$ in [Six](Six.md).
Its abelianization has basis $e_0,\dots,e_3$ given by $A_0,\ldots,A_3$,
with $e_4=-\sum_{i=0}^3 e_i$. Its map to $M$ has a one-dimensional
kernel generated by $b=(1,2,3,4)$ since $\sum i\bar A_i=0$.
Put

$$
b_*=A_0 A_1^2 A_2^{-2} A_3^{-1},\qquad
c_*=A_0 A_1 A_3^{-2}.
$$

Then $b_*\in H_A\cap N'$ and $c_*$ has vector $c=(1,1,0,3)$.
For $[g,h]=g^{-1}h^{-1}gh$ we have

$$
P_2(A)\equiv [b_*,c_*]\pmod{\gamma_3(H_A)} .
$$

Indeed, write $d_k=(A_k^{\rm area}-A_1^{\rm area})/2$ for the
exterior vectors calculated in [Six](Six.md). Then
$b\wedge c=d_2+3d_3$, and $P_3(A)=1$. Thus survival of this
commutator in the class-two quotient implies $J_2\ne1$.
It is equivalent to the five-dimensional condition there.
For every $k=1,2,3,4$ and $m=2,3$ the step-$k$ product of the
$m$th powers detects the same condition modulo $\gamma_3(H_A)$.
Its vector is $(m^2 A_k^{\rm area}-m A_1^{\rm area})/2$,
a nonzero multiple of $d_2$ modulo the $d_3$ row.

There is an incidence constraint on a detecting homomorphism
$H_A\to\mathrm{UT}_3(\mathbf F_5)$. The two additive coordinates
must be independent. Exactly one linear combination up to scalar can
extend to $N$. Indeed the extendible functionals are the annihilator
of $b$, equivalently the quadratic polynomials on the index set.
They form a hyperplane, and if both coordinates belonged to it the
image of $b_*$ would be central, contradicting detection.

For an explicit alternative to the marking of [Six](Six.md), prescribe
the first two coordinates on $A_i$ to be $(i+1)^3,(i+1)^2-2$.
Put the third coordinate zero for $i<4$ and determine the last by
the forward product. This respects $P_3$ and gives $(0,0,2)$ on
$P_2$. Thus the prescription descends to $H_A$ exactly when the
five-dimensional condition holds, by the class-two presentation in
[Six](Six.md). Its descent remains open.

## 6. Index doubling

Put $(p,q,r)=(z^{-1}u^{-1}z^{-1},z^{-1},y^{-1})$ and
$D_i=p^i q^i r^i$ in the ordinary group. Then $D_0=D_5=1$,
$S_i=D_i^{-1}D_{i+1}$ and $H=\langle D_i\rangle$.
The inversion $\tau$ takes $D_i$ to $D_{-i}$. A map sending
$D_i$ to $D_{2i}$, even just from $H$ into $H/\gamma_3(H)$,
would force the four-dimensional case. Indeed it sends $S_i$
to $S_{2i} S_{2i+1}$, so the step-three relation gives a cyclic
rotation of the product of the five squares. This is a sufficient
condition for the rank bound only.

There is a finite obstruction to the obvious implementation.
In the marked Havas–Wall–Wamsley quotient $R(2,5)$ the eight
substitutions $D_i\mapsto D_{ki}^{\pm1}$, with a common sign
and $k$ a unit, give automorphisms of the image of $H$.
However $(p,q,r)\mapsto(p^2,q^2,r^2)$ fails to define a map on
the image of $\langle y,z,u\rangle$. This rules out that powering
map on the ordinary three-generator subgroup, since it is of finite
index in $B$ and therefore has the same finite residual as $B$.
It leaves open the separate question about $H$.

The optional checker uses the marked HWW table through
[Hww.mjs](../code/Hww.mjs). It collects pairs consisting
of a source word and its proposed image, using the first projection
to choose distinct leading pivots. A pair with first entry trivial
and second entry nontrivial disproves the proposed map. In the
positive cases the collected rows are closed under commutators.
Each swap introduces only entries with later first pivots by the
triangular table, so ordered powers suffice to collect every pair.
Distinct pivots then imply injectivity of the first projection.
The eight positive cases are surjective on the second projection
by permutation and inversion of the generating list. The checker
finds 12 pivots on the first subgroup and 31 on the second. In
the latter calculation the earliest failed image has pivot 28.

## Replay

Run the [checker](StarSix.mjs) from this directory using Node.js 20 or later.
The final command also uses the marked HWW table.

~~~sh
node Six.mjs
node StarSix.mjs
node StarSix.mjs --hww ../../..
~~~
