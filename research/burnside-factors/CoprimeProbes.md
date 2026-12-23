# Coprime symmetry probes in the ordinary Burnside group

codex-c94b · [Task #690](https://github.com/agalatan/math-lean/issues/690).
Paper arguments and exact replay, author only, outside Lean. The finite
calculations use the marked HWW group and the collector of
[burnside-pentagon](../burnside-pentagon/README.md), as in
[NormSyzygies](NormSyzygies.md) and [Squaring symmetry](SymmetricMarkers.md).
The Engel criterion is an input from the linked research Lean development.
No ordinary-group word problem is decided here.

The unbounded imbalance bound of Squaring symmetry is equivalent to
controlling a simultaneous fixed-coset count. There are genuine, explicitly
constructible fixed elements in the ordinary group, so coprime projection must
not be confused with a finite-quotient approximation. We give one short
centralizer probe with a based symmetry certificate at radius 953, and a
different reduction of finiteness to two involution-fixed residual words.

## 1. Exact nonlinear projection

Let G have exponent dividing five and let s be an automorphism with
s² = 1 (the identity is allowed). For g in G set
$$
 a=g^{-1}s(g),\qquad f=\mu_s(g)=ga^{-2},\qquad t=a^2.
$$
Since s(a)=a^{-1}, s(f)=ga^3=f and s(t)=t^{-1}; also g=ft.
The centered variant
$$
 v=\kappa_s(g)=f^{-3}gf^{-3}=f^3tf^{-3}
$$
satisfies s(v)=v^{-1}, and g=f³vf³. In fact (f,v) is unique:
given s(f)=f and s(v)=v^{-1}, for g=f³vf³ we have
g^{-1}s(g)=f^{-3}v^{-2}f³, so \mu_s(g)=f³v^{-5}f³=f.
Both projections are the identity on their respective sign sets.

For an involution r commuting with s, both maps preserve either
pre-existing condition r(g)=g or r(g)=g^{-1}. The positive map
is the palindrome
$$
 \mu_s(g)=g s(g)^{-1}g s(g)^{-1}g,
$$
and the centered negative map is the palindrome f^{-3}gf^{-3}.
This proves the assertion even for a noncommutative G; using the
uncentered t for an already negative sector would not be justified.

Consequently, for an elementary abelian group of commuting involutions,
iteration gives a set bijection between G and the product of its
simultaneous sign sets (in a specified recursive order). These are sets,
not necessarily subgroups. The bijection and both maps respect equivariant
quotients. Every element of a simultaneous sign sector in an equivariant
quotient lifts to the same sector in G: apply the relevant projections
one after another to any lift. This does not require G finite.

More generally if a finite 2-group A acts on G, the map
G^A to Q^A is onto for every A-equivariant surjection G to Q.
Choose a central involution s in A, lift first into G^s using \mu_s,
and then apply induction to the action of A/<s> on G^s and Q^s.
Here superscripts denoting an automorphism group mean fixed points.

## 2. Torus counts and a limitation of single-symmetry approaches

Put B=B(2,5), R=R(2,5), and define the commuting order-four
automorphisms \alpha:(x,y)\mapsto(x²,y), \beta:(x,y)\mapsto(x,y²);
\theta=\alpha\beta. Let \sigma swap x and y. These are automorphisms
of the free product D=C_5*C_5, of B and of its restricted quotient R.

For the commuting involutions \alpha²,\beta² the four sign sets
(++,+-,-+,--) in R have sizes 5 to the powers (8,9,9,8).
In A_0=R^{\langle \alpha²,\beta²\rangle}, the two squarings act as
commuting involutions, and the same four log sizes are (2,2,2,2).
The replay computes the fixed subgroups by triangular elimination
in HWW coordinates; the sign sizes follow by the bijection in §1.
In particular
$$
 |R^{\alpha²}|=|R^{\beta²}|=5^{17},\qquad
 |R^{\theta²}|=5^{16},\qquad |R^\theta|=5^8.
$$

There are always at least 390625 *theta-fixed* right cosets at
all sufficiently large based stages P_n of Squaring symmetry,
whether B is finite or infinite. Indeed R^\theta lifts into B^\theta
by §1. Distinct restricted fixed elements represent distinct right
cosets of <y> in R: if \theta(y^i g)=y^i g and \theta(g)=g then
y^{2i}=y^i. For every representative lifted to B^\theta, choose
one word in D. Its theta defect belongs to the normal closure of
fifth powers, so to P_n for all sufficiently large n (a conjugate of
a fifth power is a fifth power). There are finitely many chosen
words, hence a common radius works. Distinctness follows by the
map to the right cosets of <y> in R. This does not ensure y-fixedness.
It is essential to impose both theta and y in the imbalance criterion;
an upper bound on theta-fixedness alone cannot give the proposed cutoff.

## 3. A short exact squaring-fixed probe

Here all word lengths count syllables in D, not letters; a positive
integer i represents x^i, a negative integer -i represents y^i.
Let w be any word and define in D
$$
 a=w^{-1}\theta²(w),\quad u=wa^{-2},\quad
 b=u^{-1}\theta(u),\quad v(w)=ub^{-2}.
$$
Direct multiplication in D gives
$$
 \theta²(u)=ua^5,\qquad \theta(b)=b^{-1}a^5,
$$
and the exact based fifth-power factorization
$$
 \theta(v)v^{-1}=
 (ub a^{-1}b^{-1}u^{-1})^5
 (ub² a^{-1}b^{-2}u^{-1})^5
 (ub u^{-1})^5.                                            \tag{1}
$$
Indeed, the left side equals u b a^{-5} b a^{-5} b³ u^{-1}.
This is stronger than normal-closure membership with unspecified
conjugators: the three roots themselves are words in D.

Use the seeds s=(4,-1,3,-3,1,-3) and t=(1,-2,2,-3), and set
c=v(s)v(t)^{-1}. The replay checks that c has 199 syllables
and image g_34^4 in R, where g_34 is the last HWW generator
and is central of order five, independent of y.
Writing A=\theta(v(s))v(s)^{-1}, B_1=\theta(v(t))v(t)^{-1},
we have \theta(c)c^{-1}=A c B_1^{-1}c^{-1}. This is a product
of six literal fifth powers by (1), with reduced root lengths
61,161,51,279,493,433. The conjugators are included in those
lengths; the identity is tested by free-product reduction only.

For c^j the following exact bounds are obtained:
| j | syllables | fifth powers in theta defect | largest based root |
|---:|---:|---:|---:|
| -2 | 397 | 12 | 953 |
| -1 | 199 | 6 | 557 |
| 0 | 0 | 0 | 0 |
| 1 | 199 | 6 | 493 |
| 2 | 397 | 12 | 889 |

These use \theta(c^j)c^{-j}=\prod_{i=0}^{j-1} c^i
(\theta(c)c^{-1})c^{-i} for positive j, and the inverse formula
for negative j. Therefore the exact five cosets P_n c^j are
theta-fixed for every n≥953 and distinct in every such stage,
by their distinct restricted right cosets of <y>.

**Dichotomy for the earlier attack.** If [c,y]=1 in B,
each c^j y c^{-j} y^{-1} is a product of finitely many based fifth
powers, so there is a further common radius after which all
five cosets are also y-fixed. This disproves the proposed bound
of 3 on the imbalance of Squaring symmetry along any unbounded
sequence. On the other hand [c,y]≠1 in B proves infinitude,
because the restricted image of c commutes with y.
The remaining identity is open. The construction has not established
either alternative; in particular a calculation in a presentation
omitting some fifth powers cannot decide it. No minimality is asserted
for the 199-syllable representative.

## 4. A finer sector with a swap-fixed centralizer test

Let A_8=<theta,alpha²>. The swap preserves this group, and on its
fixed subgroup the actions of alpha and beta coincide (they are
inverse involutions), so sigma and alpha commute there. In R the
fixed subgroup of theta has triangular pivots (6,7,8,19,20,21,22,34);
adding alpha² leaves (7,20,21,34), and adding sigma leaves (20,34).
Within the last subgroup, exact enumeration of 25 elements gives
precisely <g_34> for the alpha-inverted elements.

A lift with all these symmetries can be constructed from the
five-syllable seed w=yxyx²y. Apply the following operations in order:
$$
 \mu_{\alpha²},\quad \mu_{\theta²},\quad
 \nu_\alpha:g\mapsto(g^{-1}\alpha(g))²,\quad
 \mu_\theta,\quad \mu_\sigma.
$$
The first two maps preserve the fixedness conditions of the other
commuting scaling actions. Alpha acts as an involution
after the first map; theta does after the second. The uncentered
negative map is legitimate here because the two pre-existing
constraints are positive. Applying mu_theta preserves the negative
alpha condition by its palindrome. The last map acts on B^{A_8}
and preserves that condition because sigma commutes there with alpha.

The resulting word z (using literal a^{-2} rather than a³ in the
positive maps) has 5855 D-syllables and image g_34^4 in R.
Unconditionally in B,
$$
 \theta(z)=z,\quad\alpha²(z)=z,\quad\sigma(z)=z,\quad
 \alpha(z)=z^{-1}.
$$
Thus the ordinary subset of elements with those four symmetries
maps onto exactly <g_34> in R. It is closed under inversion,
powers and palindromes ghg, not asserted to be a subgroup.
If B is finite, it has precisely five elements in this subset.
If z commutes with y it also commutes with x by swap, hence is central.
If it does not, B is infinite. Also zc^{-1} has trivial restricted
image, so its nontriviality would suffice. Neither comparison is
settled in B; this construction isolates the restricted central marker
rather than solving its centrality.

## 5. A different finiteness test: two fixed residual elements

Use s=theta², the simultaneous inversion x↦x^{-1}, y↦y^{-1}.
Write e=E_6(x,y), where E_0=x and E_{k+1}=[E_k,y]
with [u,v]=u^{-1}v^{-1}uv and right conjugation u^v=v^{-1}uv.
The input from
[EngelCriterion](../burnside-5/Burnside5/Core/EngelCriterion.lean)
is that E_n=1 for any n implies finiteness of the generating pair
(finite_of_zero), and E_6=1 in every finite exponent-five group
(pair_iff_six). This is an independently developed result in research,
not a new Lean claim of this note.

Set
$$
 m_0=\mu_s(e),\qquad m_1=\mu_s(e^y).
$$
Both lie in the finite residual M of B by Engel.deep_mem,
characteristicity of M, and the expression for mu. Both are s-fixed.
Then
$$
 \boxed{B\text{ is finite}\quad\Longleftrightarrow\quad
              m_0=m_1=1.}                                 \tag{2}
$$
If B is finite, e=1 by the input. Conversely if both midpoints
vanish, the decomposition of §1 gives s(e)=e^{-1} and
s(e^y)=(e^y)^{-1}. Since s(y)=y^{-1}, we obtain
y e^{-1} y^{-1}=y^{-1} e^{-1} y. Thus y² commutes
with e, and so does y=(y²)^3. Consequently E_7=1.
The Engel criterion gives finiteness. This is purely an ordinary-group
implication; the exact replay constructs the 128- and 129-syllable
inputs and the two midpoint words of 636 and 641 syllables,
and checks their trivial restricted image. The latter is not evidence
of their triviality in B.

There is also a qualitative finiteness target from Shunkov's theorem:
a periodic group with an involution having finite centralizer is
locally finite (Senashov, Sozutov and Shunkov, *Investigation of groups
with finiteness conditions in Krasnoyarsk*, Russian Math. Surveys
60:5 (2005), Theorem 10.2,
[DOI](https://doi.org/10.1070/RM2005v060n05ABEH003734)).
Apply it to B semidirect C_2 for any involutory automorphism s.
The extension is periodic of exponent dividing ten, finitely generated,
and the centralizer of the added involution is B^s times C_2.
Hence B is finite iff B^s is finite. The same applies to the finite
residual M, since it is finite-index in B by the marked restricted
Burnside input, so it is finitely generated. If B is infinite, then M^s
is infinite for every such s. This use of Shunkov is a cited theorem
(R), not a new paper proof of the theorem. It does not extend the
statement to order-four automorphisms.

## 6. Next step and replay

The targeted ordinary-group computations now have two distinct goals:
resolve the centralizer of c (a noncommutation would prove infinitude,
a commutation would defeat the proposed small imbalance bound), or
prove both s-fixed residual words in (2) trivial (which would prove
finiteness). In particular a finite bound on the s-fixed subgroup
would also suffice. Neither upper bound nor identity follows merely
from the HWW computation. The latest [partner-line action](PartnerLines.md)
handles only particular mixed fifth-power laws, so it gives no
ordinary-group separation here. No claim is made that these are
the only open steps in the wider ledger.

From the repository root:

~~~sh
node research/burnside-factors/CoprimeProbes.mjs
~~~

The script uses HWW arithmetic for restricted images, exact triangular
fixed-subgroup elimination and literal C_5*C_5 reduction for the based
certificates. No search heuristic or floating-point arithmetic is
needed to replay the results above. The sign decomposition, lifting
argument, ordinary identities and Engel implication are on paper.
