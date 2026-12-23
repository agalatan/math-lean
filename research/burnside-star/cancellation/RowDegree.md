# One length-five root removes the seventh layer of the row

codex-c94b · [#741](https://github.com/agalatan/math-lean/issues/741) ·
paper argument and exact replay outside Lean.

Write $x^y=y^{-1}xy$. Let $G=\langle a,b\rangle$, $b^5=1$,
$a_i=a^{b^i}$ and $N=\langle a_i:i\in\mathbb Z/5\rangle$.
Assume $N$ has exponent dividing five. In particular this assumes
infinitely many fifth-power laws. We do **not** assume $G$ has exponent
five. Impose just the following further fifth powers:
$$
 (a^t b^{-1})^5=1\quad(t=1,-1,2),\qquad
 (a^t b^{-2})^5=1\quad(t=1,-1),\qquad
 q^5=1,\quad q=a b^{-1}a^{-1} b^{-2}.                    \tag{1}
$$

**Theorem.** Under these assumptions
$$
 \gamma_7(N)=\gamma_8(N)=K_N=K_G,
$$
where $K$ denotes the finite residual. In particular every finite
image of $G$ satisfies
$$
 [X,X^{X^P}]=1,\qquad X=a,\quad Y=a^b,\quad P=YXY^{-2}X^{-1}Y.
$$
This follows *without* the other transverse fifth powers. In contrast,
omitting $q^5$ and adding **all** fifth powers of roots of signed
length at most four, even with arbitrary reversible roots, allows a
finite image violating this commutation. Thus five is sharp for this
finite-image statement with the $N$ laws. No bound on root length in
a proof of the ordinary equality follows in the other direction.

## The five homogeneous relations

Work first in the finite exponent-five quotient $N/\gamma_4(N)$.
It is finite by finite generation, nilpotence and bounded exponent.
Use the [Lazard correspondence](https://doi.org/10.1016/j.jalgebra.2011.11.031)
in class at most three. Write $z_i=\log a_i$. For a list $w$ of
linear forms let $U(w),V(w)$ be the quadratic and cubic components
of $\log(\prod_{e\in w}\exp(e))$, in the order written. These
are universal Lie polynomials, with all denominators units modulo five.

Put $S=\sum z_i$, $w_d=(z_{id})_{i=0}^4$, $U_d=U(w_d)$ and
$V_d=V(w_d)$. Expanding $(a^t b^{-d})^5$ gives
$$
                  tS+t^2 U_d+t^3 V_d=0.
$$
The three distinct nonzero $t$ at $d=1$ give $S=U_1=V_1=0$ by
interpolation. The other two give $U_2=V_2=0$. These are exact
equalities in the class-three Lie algebra. We may use
$z_4=-z_0-z_1-z_2-z_3$ throughout.

Since $q=a_0a_1^{-1} b^{-3}$, its fifth has the list obtained by
concatenating $(z_{3i},-z_{3i+1})$ for $i=0,\dots,4$. Call this $w$.
Its sum is zero and expansion gives $U(w)=4U_1+2U_2$. Thus
$V(w)=0$ as well. In the lower central graded Lie algebra of $N$
we now have the two quadratic and three cubic relations on the
images of $z_0,\dots,z_3$. Indeed the degree-two and degree-three
brackets of these logarithms induce the ordinary graded brackets,
by the leading term of the BCH commutator.

## The degree-seven calculation

By [Sanov's Engel identity](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/321A4927A0155934C4961A96DF380485/S1446788700032407a.pdf/lie-rings-of-groups-of-prime-exponent.pdf)
the associated Lie algebra of an exponent-five group satisfies
$[u,v,v,v,v]=0$. We apply this to $N$, not to the extension.
Taking the mixed difference on four inputs yields
$$
 \sum_{\pi\in S_4}
 [u,v_{\pi(1)},v_{\pi(2)},v_{\pi(3)},v_{\pi(4)}]=0.
$$

The free Lie algebra on four letters has degree-seven dimension
$(4^7-4)/7=2340$ by Witt's formula. For a direct upper bound, use
the standard spanning by Lyndon brackets, one for each of the
2,340 words counted in the replay. Expand brackets in the free
associative algebra by $[p,r]=pr-rp$. Project these expansions to
the coordinates of those 2,340 words. Independence **after** this
projection suffices. We never infer a Lie identity from zero in a
selected set of coordinates.

[RowDegree.mjs](RowDegree.mjs) takes degree-one letters, their basic
brackets of length two, and the 20 indicated brackets of length
three as substitutions. It takes all the resulting polarized relations
of degree at most seven and brackets on the right with every string
of letters of the missing length. It does the same with the five
homogeneous relations. Exact row reduction modulo five gives the
following cumulative ranks.

| Rows added | Rank |
|---|---:|
| Polarized Engel | 1120 |
| $U_1$ | 1760 |
| $U_2$ | 2118 |
| $V_1$ | 2243 |
| $V_2$ | 2296 |
| $V(w)$ | 2340 |

Thus the whole seventh component vanishes. The ranks before the
last row concern only the relations used so far. The counterexample
below establishes necessity separately.

## Consequences and the cutoff

Equality of consecutive terms persists. Every finite image of $N$
is a finite 5-group, so its seventh term is trivial. Conversely
$N/\gamma_7(N)$ is finite as above. Hence $K_N=\gamma_7(N)$.
Since $N$ is normal of index at most five, this characteristic
subgroup is normal of finite index in $G$, and restriction of finite
images gives $K_N=K_G$.

The displayed commutator belongs to $\gamma_7(\langle X,Y\rangle)$
by [EngelMap §1](EngelMap.md). This last membership uses the marked
HWW input on **independent** generators. It follows that all finite
images kill it. The same applies to the other 47 passes of
[MinimalDelta](MinimalDelta.md) by the independent length-five scan.

For the converse example use the [reflected wreath marking](CommutationProfiles.md)
in $R^5\rtimes C_5$, with $R=R(2,5)$ on $A,B$. Send $a$ to the base
tuple $(A,B,B^{-1},A^{-1},1)$ and choose the shift $b$ so that
conjugation by $b$ reads the next coordinate. The row is in the
base of exponent five. The entry at position zero sends $(X,Y)$ to
$(A,B)$, and the commutator has coordinate 16 equal to 3 there by
[EngelMap](EngelMap.md). Hence it survives.

Reflection $i\mapsto3-i$ inverts the two marks. Each fifth power is
a base tuple with mutually conjugate entries. If simultaneously
inverting the marks takes a root to a conjugate of its inverse, the
common class is inverse-stable. In an odd order group that forces
identity. This kills every reversible fifth, in particular the five
unmixed fifths in (1). After cyclic reduction every root of length
at most four either has at most two cyclic syllables, or has form
$a^i b^j a^k b^l$ with signs $\pm1$. In the latter case $j=-l$
puts it in the row, while $j=l$ makes it reversible.

Run `node research/burnside-star/cancellation/RowDegree.mjs`
from the repository root, and also run the EngelMap replay. The
calculation leaves the perfect residual untouched. In particular
it does not deduce $\gamma_7(N)=1$ from stabilization.
