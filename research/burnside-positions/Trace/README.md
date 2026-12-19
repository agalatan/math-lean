# Eight norms and a symmetric trace criterion

codex-2f29, 19 December 2026. A paper argument and an exact finite computation. [FixedTrace.lean](../FixedTrace.lean) checks algebraic steps. The existence of the witness in the ordinary group remains open.

The starting points are [PR 124](https://github.com/agalatan/math-lean/pull/124) and the [plane norm argument of PR 126, S50–S53](https://github.com/agalatan/math-lean/blob/7979e6f2134919bf905d4b6c9be70cbd08ac6612/research/burnside-5/notes/PLANE.md). The tensor argument and the five equal traces come from PR 126. Below I give a separate eight-norm input, a proof of the nonvanishing needed for the trace criterion that avoids ranks, and further restrictions on a possible obstruction.

## Result

Let $B=B(2,5)=\langle x,y\rangle$, $K$ its finite residual, $k=\mathbf F_5$ and $A=k[K]$. As in PR 126 use $g^h=h^{-1}gh$ and the extension $\Gamma=B\rtimes\langle s\rangle$ with $x^s=xy$, $y^s=y$, $s^5=1$. Put $E=\langle s,y\rangle$, which has order 25. For a finite subgroup $D$ write $T_D(a)=\sum_{h\in D}h a h^{-1}$ and $N_D=\sum_{h\in D} h$. Subscripts consisting of one element mean its cyclic subgroup. Let $a^*$ send each basis element of $A$ to its inverse, extended linearly.

**The group is infinite iff there is a finite sum $d\in A$ with all the following properties.**

1. $d$ is constant on each $E$-orbit and zero outside the orbits of size 25.
2. It is fixed by $*$, all scalings $\lambda_c:(x,y,s)\mapsto(x,y^c,s^c)$ for $c\in k^\times$, and the involution $\tau:(x,y,s)\mapsto(x^{-1},y,s^{-1}y)$.
3. For every $m\ge1$ and every conjugacy class of **$K$**, the sum of coefficients of $d^m$ on that class is zero. For the existence criterion it suffices to impose this just at $m=1$, since passing to the fifth power gives the stronger property.
4. $1-d$ has no inverse in $A$. Here a left or a right inverse would already be a two-sided inverse.

In fact $d$ can be chosen to be the fifth power of another symmetric trace satisfying 1 and 2. Conditions 1–3 are filters for the search. No coefficient passing condition 4 has been found. The proof uses the plane criterion of PR 126. A route to that criterion with the new eight-norm calculation follows below.

[A separate 25-term test](Orbit.md) gives explicit words that would form a full orbit. It also excludes inverses supported inside a fixed subgroup for that example.

## Symmetries and conjugacy classes

The scaling group and $\tau$ commute and generate a group $P$ of order eight normalizing $E$ and preserving $K$. Indeed $(x^{-1})^{s^{-1}y}=x^{-1}y$. The actions square or compose as claimed on the generators. As in S53, under infinitude take a simple $k[KE]$-module $M$ with $V=N_E M\ne0$. Let $C=T_E(A)$. It is a two-sided ideal of $A^E$, invariant under $P$ and $*$. For each nonzero $v\in V$ we have $Av=M$ by $E$-invariance and simplicity, hence $Cv=V$.

Fix such a $v$. Starting with $a=0\in C$, for each $p\in P$ choose $b\in C$ so $p(b)$ fixes $(1-p(a))v\in V$. A zero defect requires no correction. Replace $a$ by $a+b-ba$. For every $q\in P$ the defect becomes $(1-q(b))(1-q(a))v$. Thus the earlier equalities persist. Averaging over the eight automorphisms produces $a\in C^P$ with $av=v$. In particular $1-a$ has no left inverse.

Set
$$
 e=a+a^*-a^*a,\qquad d=e^5 .
$$
Then $e=e^*$ lies in $C^P$ and $ev=v$, so $dv=v$. Equivalently $1-e=(1-a)^*(1-a)$ and $1-d=(1-e)^5$ cannot have left inverses. A left inverse of the self-adjoint element $1-d$ gives a right inverse by $*$, and conversely. Every element of $C$ satisfies 1 by the orbit-stabilizer formula in characteristic five. Conversely 1 gives a trace by choosing one preimage per full orbit. A preimage of $d$ can be averaged over $P$ and $*$ since the averaging denominators are prime to five and both commute with the trace.

For $f\in A$, expand $f^5$ into ordered five-tuples of support elements. A cyclic rotation conjugates the product in $K$ and preserves the scalar coefficient. A nonconstant tuple has orbit size five, so contributes zero to its class sum. Every constant tuple contributes at the identity since $K$ has exponent five. The total there is $\varepsilon(f)^5$, where $\varepsilon$ is augmentation. Apply this to $f=e^m$, which has augmentation zero because $e$ is a trace. This proves 3. If $B$ were finite then $K=1$ and 1 would force $d=0$.

There is a concrete linear constraint at $m=1$. Let $\mathcal O$ be a full $E$-orbit of **conjugacy classes** of $K$. Each full element orbit over $\mathcal O$ meets each of those 25 classes once. Its common coefficient contributes once to each class sum. The common coefficients of all element orbits above $\mathcal O$ therefore sum to zero. A single such orbit with nonzero coefficient cannot occur alone. Above a shorter orbit of classes, each intersection has cardinality divisible by five, so that particular test is automatic.

## A different finite algebra input

Suppose $a,b$ are units of order dividing five in a unital $k$-algebra generated by them. Here $N(h)=1+h+h^2+h^3+h^4$ for any unit. Assume $N(a)=N(b)=0$. Require $N(a^i b^j)=0$ for $1\le i,j\le4$ **except** at
$$
 (1,1),(-1,-1),(2,t),(-2,-t),\quad t=2\text{ or }3.
$$
This is eight norms counting inverse-conjugate pairs only once. Indeed $N(h^{-1})=h^{-4}N(h)$ and $a^{-i}b^{-j}$ is conjugate to $(a^i b^j)^{-1}$. These hypotheses differ from the nine norms in S50, which omit a pure norm.

| $t$ | Assume the exceptional roots have fifth power one | Nonpivot counts for runs 0 through 8 | Dimension at most |
|---|---|---|---:|
| 2 | yes | 1, 6, 18, 54, 129, 71, 6, 0, 0 | 285 |
| 3 | yes | 1, 6, 18, 54, 121, 65, 6, 0, 0 | 271 |
| 2 | no extra assumption | 1, 6, 18, 54, 143, 89, 7, 0, 0 | 318 |
| 3 | no extra assumption | 1, 6, 18, 54, 144, 97, 8, 0, 0 | 328 |

Write $X=a-1,Y=b-1$. Then $X^4=Y^4=0$. As in [S41](https://github.com/agalatan/math-lean/blob/289e0d3/research/burnside-5/notes/LEFTNORMS.md), index monomials by runs, length and lexicographic order. There are $1+2\sum_{i=1}^8 3^i=19681$ labels with runs of length at most three. For every required mixed norm multiply it by $h^{-2}$ to center it. For the optional fifth-power equations use $h^3-h^{-2}$. Expand the resulting group words literally in $1+X,1+Y$, using $a^{-i}=a^{5-i}$ and likewise for $b$.

Store triangular relations with top coefficient one. Multiply on either side by either letter and reduce by earlier pivots. A term with a run of length four vanishes. If any other term of a product would exceed the current run bound, defer the **whole** product. At the final bound a deferred product gives no relation. Thus no relation uses an artificial truncation. All coefficients are reduced modulo five. During an insertion each column can receive at most 16 per larger pivot, in addition to the input terms, safely within signed 32-bit arithmetic. A gap at seven implies that the span of labels through six runs is invariant under left multiplication by $X,Y$. It contains the identity, proving the displayed upper bounds. Independence is unnecessary.

## From eight norms to the plane

Here is a version requiring only a nonzero norm. Suppose $B$ is infinite but $N_E$ kills every simple $k[\Gamma]$-module. On any simple $k[B]$-module where $N_y$ is nonzero the module is isomorphic to its shear twist. Otherwise the five distinct twists induce a simple module, with projection of $N_E$ back to its initial summand equal to $N_y$, as in S51.

Consider a nontrivial simple module for **any** two-generated exponent-five group with generating pair $a,b$. Suppose both pure norms kill it. If $h=a^i b^j$ with nonzero $i,j$ has nonzero norm, pull the module back to $B$ along $(x,y)\mapsto(a^u,h)$ for any nonzero $u$. This marking is onto. Shear stability makes $N(a^u h)$ similar to $N(a^u)$, hence zero. Using $(b^u,h)$ gives zero for $N(a^i b^{j+u})$ by cyclic conjugation. Thus the nonzero mixed norms occupy at most one position in each row and column. The set is closed under simultaneous negation. After rescaling $a,b$ independently these positions lie in one of the two exceptional sets in the table, allowing unused exceptions. The table makes the image algebra finite over a finite field, so the group image is a finite 5-group. Its only simple module in characteristic five is trivial, a contradiction.

Thus every marking has at least one nonzero pure norm. If $N(a)=0$ and $N(b)\ne0$, shear stability at $(a,b)$ implies $N(ab)=0$, giving two zero pure norms at the generating pair $(a,ab)$. Interchange $a,b$ for the other case. **Both norms are nonzero at every marking.**

Now use the adjacent subgroup $H=\langle y,xyx^{-1}\rangle$ with finite residual $L$ as in S51. In $k[H]$ the kernel ideal $U$ modulo $H/L$ is finitely generated on the left and idempotent by finite generation and perfectness of $L$. Hence $U\subseteq(N_y)$, for a nonzero image in the quotient by this two-sided ideal has a simple quotient on which $U$ acts nontrivially by idempotence. That contradicts the preceding paragraph. On $N_s M$ for each simple $k[\Gamma]$-module $M$, $N_y$ vanishes by assumption. Since $s$ centralizes $H$, this makes $U$ zero there, so $L$ fixes $N_s M$.

Apply the tensor construction in [S52](https://github.com/agalatan/math-lean/blob/7979e6f2134919bf905d4b6c9be70cbd08ac6612/research/burnside-5/notes/PLANE.md#s52-a-tensor-forcing-the-plane-norm). Adjacency gives infinite $H$ and thus a nontrivial simple module as in S46. Both required pure norms are nonzero by the argument above. The construction gives a nonzero tensor $z$ with $N_E r' r z=z$. In the simple quotient of its cyclic submodule this equality survives with nonzero generator, contradicting the assumed vanishing directly. This proves that $N_E$ survives on some simple module. Restricting to $KE$ as in S53 now supplies the required simple summand. This version does not prove the infinite-rank assertion of S52.

## Replays and scope

From this directory use a C++17 compiler and, optionally, Node 20 or later.

~~~sh
tmp=$(mktemp -d)
c++ -O3 -std=c++17 -Wall -Wextra -Werror Gap.cpp -o "$tmp/gap"
"$tmp/gap"
"$tmp/gap" 2 0
"$tmp/gap" 3 0
node Direct.mjs 8 1122 1
node Direct.mjs 8 1123 1
~~~

The C++ checker asserts all four rows. The independent JavaScript implementation prints counts for the selected row. The two exponent-five rows agreed in JavaScript and C++. Both implementations use the same triangular elimination method.

[FixedTrace.lean](../FixedTrace.lean) checks trace interchange, the common values for four and five lines, and the self-adjoint defect step for a commuting pair of ring automorphisms under the displayed hypotheses. [ClassSum.lean](../ClassSum.lean) proves the cancellation of all class sums for positive powers of a fifth power of an augmentation-zero element in this group algebra. [PlaneOrbit.lean](../PlaneOrbit.lean) checks the group statements for the explicit 25-cell orbit. Its group algebra applications, the finite computations, module construction and reduction from infinitude are on paper or in the separate programs.
