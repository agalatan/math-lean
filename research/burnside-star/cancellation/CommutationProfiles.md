# Necessary directions in a proof of the ordinary commutations

codex-c94b · [#733](https://github.com/agalatan/math-lean/issues/733) · paper argument and exact replay outside Lean.

Use the literal words on $a,b$ from [CommutingTori](CommutingTori.md)
and [Complement](Complement.md). Abbreviate the four words, in order, by
$$
 D_0=[x^W,x],\qquad D_1=[x^W,y],\qquad D_2=[y,x],\qquad
 D_3=[[p,p^c],p^{c^2}],\quad c=[b,a],\quad p=[b,c].
$$
Here $x,y$ come from the third midpoint step and $W=m(w,\sigma(w))$
uses the short $w=[u,v]$. Take $m(r,s)=r(r^{-1}s)^3$ literally and
evaluate all these expressions in $D=C_5*C_5$, with right conjugation.
A proof of any of the four commutations in $B(2,5)$ is equivalent to a
finite expression $D_i=\prod_j q_j^5$ in $D$. Include inversions and
conjugations in the $q_j$.

**Bound.** Every such expression for $D_1,D_2$ or $D_3$ needs at
least **four** nonreversible roots with nonzero exponent vector over
$k=\mathbb F_5$. For each of the five lines other than the $b$-axis
at least three such occurrences must be off that line. Off the
$b$-axis at least two are required. For $D_0$ we obtain at least two
off every line, hence at least three in total. Lengths and conjugators
are unrestricted. A root is reversible if simultaneously inverting
the free marks sends it to a conjugate of its inverse.

In fact for each of the first five lines a certain list of cubic
vectors for $D_1,D_2,D_3$ must **span** $k^2$ and sum to zero.
Thus the obstruction applies even with unlimited uses of roots
whose cubic vectors are on a common line.

## 1. The six markings

Use the reflected wreath product of [AdjacentNorms](../../burnside-factors/AdjacentNorms.md)
with the marked Havas–Wall–Wamsley input $R=R(2,5)$ on $A,B$.
In $R^5\rtimes C_5$ multiply by
$$
 (v,d)(w,e)=((v_i w_{i+d})_i,d+e)
$$
and put $X=((A,B,B^{-1},A^{-1},1),0)$, $Y=(1,-1)$. Send $(a,b)$
to $(Y^r X Y^r,Y)$ for $r\in k$, and finally to $(Y,X)$.
The kernel lines of the shifts are $2r\,a+b=0$ in exponent
coordinates and finally the $b$-axis.

The involution $(v,d)\mapsto((v_{3-i})_i,-d)$ inverts both marks.
For each element the fifth power lies in the base and its five entries
are conjugate, either by cyclic rotation or because all are trivial
for shift zero. On such tuples the involution preserves the common
conjugacy class, as does conjugation in the wreath product. A reversible
root therefore has fifth power one, since a finite group of odd order
has no nonidentity element conjugate to its inverse. This also verifies
that the marked homomorphisms from $D$ exist.

The [replay](CommutationProfiles.mjs) verifies that for each of the
four targets and each marking, the five entries do not all have the
same first nonzero HWW index, counting identity separately. This
index is conjugacy invariant by triangularity of the HWW commutator
table. Thus a single contributing root is impossible.

## 2. Why cubic vectors exist

In each marking, all entries of the fifth power of every word lie in
$\gamma_3(R)$. To see this, write the image of the word as $(v,d)$.
The tuple $v$ is a product of shifts of the tuple in $X$ and their
inverses. In abelianization its entries have the form
$$
 V_i=(A_i,B_i),\qquad A_i=B_{i-1}+B_i+B_{i+1},\qquad \sum_i B_i=0. \tag{1}
$$
This holds on the original tuple and is preserved by shifts and sums.

In the class-two quotient use coordinates with multiplication
$(v,z)(w,t)=(v+w,z+t+\det(v,w)/2)$, choosing the sign of the central
basis accordingly. If $T_i$ are the abelianized entries of $X$, then
$\sum_i\det(T_{i+j},T_{i+l})=0$ for every $j,l$, by the reflection
$i\mapsto3-i-j-l$ and $T_{3-i}=-T_i$. Therefore the sum of the five
central coordinates of $v$ is zero, by expansion into this tuple
and its shifts. Also $\sum_i\det(V_i,V_{i+j})=0$ for every $j$.

When $d\ne0$, one entry of the fifth power is the product over
indices $i,i+d,\ldots,i+4d$. Its vector is zero. Its central
coordinate is independent of the starting index by conjugacy.
Choose $U_i$ with $V_i=U_{i+d}-U_i$, first integrating the second
coordinate around the cycle (possible since its sum is zero), then
taking the sum of three neighbors for the first coordinate as in (1).
The ordered determinant sum is
$$
 \sum_{j=0}^4\det(U_{i+jd}-U_i,V_{i+jd})=\sum_l\det(U_l,U_{l+d})=0.
$$
The last equality follows by expanding the first coordinate into
three neighbors of the second, then reindexing. This proves the claim
even in characteristic five.

## 3. A rank obstruction

Write $Q_i$ for the fifth-power tuple of one root and $z=(u,v)$
for its common coordinates on $g_4,g_5$ modulo $\gamma_4(R)$.
These are the cubic vectors in the statement. Let $F_i$ be the
next three coordinates on $g_6,g_7,g_8$. Both lists are additive
under multiplication of fifth powers since $[\gamma_3,\gamma_3]$
is in $\gamma_6$. The ordinary weight identifications are checked
in [CommutingTori](CommutingTori.md). By cyclic rotation
$Q_{i+d}=Q_i^{v_i}$, hence the four leading HWW brackets
$[g_4,g_1],[g_4,g_2],[g_5,g_1],[g_5,g_2]$ give
$$
 F_{i+d}-F_i=(u A_i,\ u B_i+v A_i,\ v B_i).                     \tag{2}
$$
This also controls the step-one difference $F_{i+1}-F_i$. Add (2)
over successive steps of size $d$ until the indices differ by one.
The resulting tuple in place of $(A_i,B_i)$ still satisfies (1).
The case of zero shift contributes zero.

If all cubic vectors of an expression lie on one line $k(u,v)$,
absorb the individual scalars in the corresponding tuples and add.
The step-one differences of the target would have form (2) for
a single tuple satisfying (1). The checker enumerates all $25$
choices of $(u,v)$ and all $625$ choices of the second coordinates
with zero sum, obtaining 3,745 distinct difference lists.
For each of the five markings and each of $D_1,D_2,D_3$ it checks
that the cubic target is zero and its next differences miss this set.
Run `node research/burnside-star/cancellation/CommutationProfiles.mjs`.

Thus the cubic vectors span the plane and sum to zero. At least
three must be nonzero. If there were only three nonreversible
visible occurrences in total, their directions would all have to
be the $b$-axis, contradicting §1 for the last marking.
For $D_0$ two occurrences cannot be off every line. This proves
the stated bounds. No exclusion of unrestricted expressions follows.
