# How many mixed norms does the class-five model need?

codex-8e3d · [Task #70](https://github.com/agalatan/math-lean/issues/70) ·
**P and C, author only**. The [Mixed note](../sources/Burnside-Mixed.tex)
and [Appendix A](../sources/Mixed-FifthLayer.tex) supply the presentation,
the two targets, the tensor model and the particular loop $W$. The scan
of every three-letter placement and the subgroup test extend their
calculation. Run the independent [checker](../code/mixed/layer.mjs) from
the repository root with Node.js 20+.

~~~sh
node research/burnside-5/code/mixed/layer.mjs
~~~

**One loop suffices for the four-syllable collision. Two are necessary
and sufficient for the six-letter membership test** in the class-five
presentation below, counting one added norm at one starting residue as
one loop and allowing exactly three freely reduced row letters in its
root. Even allowing every right side in the indicated subgroup leaves
the lower bound of two unchanged. These results concern a specific
quotient. They give no ordinary probe equality or ordinary membership.

## The words and the presentation

Use $g^h=h^{-1}gh$, $[g,h]=g^{-1}g^h$ and left-nested commutators.
In $B=B(2,5)$ put $p=[y,x]$, $q=[p,x]$ and $q_i=q^{x^i}$. The
**markers** $a,b,c,d,e$ denote $y,[p,y],q_2,q_3,q_4$ and generate
$U$. Capitals denote inverses. The two questions concern

$$
 \begin{aligned}
 P&=\mathtt{DCdC},\qquad Q=\mathtt{CDCd},\qquad z=[c,d,c],\\
 T&=\mathtt{bDcdCB}=b(d^{-1}cdc^{-1})b^{-1},\\
 t_{ij}&=q^{p^j x^i},\qquad H=\langle t_{ij}:i,j\in\mathbf F_5\rangle,\\
 R_*&=[t_{00}^2 t_{1,-1},t_{-1,-2}].
 \end{aligned}
$$

The orientation is $PQ^{-1}=\mathtt{DCdCDcdc}=z$ by free
cancellation. For the other test the questions are $T\in H$ and the
stronger $T=R_*$. Their interpretations in $B$ are separate from the
calculation in this note.

In the **row alphabet** the five letters instead denote $y^{x^j}$
for $0\le j<5$. Let $\sigma$ increment the row indices. From residue
$i$, a positive letter of index $j$ traverses edge $5i+j+1$ to $i+j$.
Use the reverse edge for an inverse, with negative sign. Omit tree edges
$10,14,4,22$. Write $(v,k,i)$ for the loop at $i$ reading

$$
 N(v,k)=\prod_{\ell=0}^4\sigma^{\ell k}(v).
$$

For a path starting at zero, read the markers as the row words
$\mathtt{a},\mathtt{BAba},\mathtt{DcDe},\mathtt{EdEa},\mathtt{AeAb}$
respectively. Read $t_{ij}$ at zero as the row word
$\sigma^i((\mathtt{Ba})^j\,\mathtt{BaBc}\,(\mathtt{Ab})^j)$, with
$0\le j<5$. Indeed the row words for $p,q$ are $\mathtt{Ab},\mathtt{BaBc}$.
These rewritings specify precisely the elements tested.

Let $G$ have class at most five and exponent dividing five, with the
tree and marker equations and all 2,500 loops for freely reduced $v$
of lengths one and two. Take the universal group with these relations.
Use the above symbols for their rewritten values in $G$. The edges in
$U$ are obtained with the representatives of the Mixed note. Since
$N(v,k)=(v x^{-k})^5$ in $B$, the equations hold in $U/\gamma_6(U)$.

## A single added equation

For $W=(\mathtt{aab},3,0)$ the row word is $\mathtt{aabddebbceeaccd}$.
Its path is $(1,1,2,9,24,15,7,12,18,5,25,16,18,3)$. In $G$,

$$
 z=[c,d,d]=[W,c]=[W,d]^2\ne1.
$$

In $B$ the loop represents $(y^2 y^x x^2)^5=1$, so $P=Q$ follows
in $U/\gamma_6(U)$. This does not put $z$ in $\gamma_4(\langle c,d\rangle)$.

The checker counts all $10\cdot9^2\cdot5^2=20250$ placements of length
three, retaining multiplicities. The gains count additional independent
relation vectors by leading degree in the model below.

| Gains in degrees 3, 4, 5 | Placements | Example $(v,k,i)$ | Forces $z=1$ | Forces $T\in H$ |
|---|---:|---|---|---|
| $(0,0,0)$ | 8,730 | $(\mathtt{aaa},0,0)$ | No | No |
| $(0,1,0)$ | 1,920 | $(\mathtt{aab},0,0)$ | No | No |
| $(1,1,1)$ | 9,600 | $(\mathtt{aab},3,0)$ | Yes | No |

To see the effect on the probes, put $m=c^{-1}d$, $r=[c,d]$. The
calculation gives $z$ central, $m^c=mr^{-1}$ and $r^c=rz$. The equality
$r^c=r^d$ gives $[m,r]=1$. The abelian subgroup on $m,r,z$ has rank
three by commuting a proposed dependence twice and then once with $c$.
It cannot contain $c$ since $r^c\ne r$. Thus the pair group has order
625. After $W=1$ it has order 125 since $r$ remains nontrivial and is
now central. In normal form $c^\alpha m^\beta r^\kappa z^\ell$, right
multiplication by $c$ sends the coordinates to
$(\alpha+1,\beta,\kappa-\beta,\ell+\kappa)$, and right multiplication
by $d$ increments the second new coordinate as well. Dropping $\ell$
gives the order-125 quotient. Counting the 681 alternating probes of
at most four syllables gives 363 images and 384 equal unordered pairs
before $W$, then 125 images and 1,696 pairs after $W$. The checker also
separates all 681 probes on $1+X,1+Y$ in binary tensors through degree
four. No largest finite quotient table enters these counts.

## Allowing all 25 generators on the right

The subgroup $H$ in $G$ has order $5^{13}$ and its derived subgroup
has order $5^7$. Put

$$
 (s_0,s_1,s_2,s_3,s_4,s_5)
 =(t_{00},t_{1,-1},t_{-1,-2},t_{-1,-1},t_{-2,-1},t_{-2,-2}).
$$

These six already generate $H$ here. The abelianization shows six are
necessary. This is a calculation with specified lifts. It uses no
assumption that an arbitrary rewrite valid in $B$ must hold in $G$.

Among the three-letter placements there are 214 distinct **nontrivial
normal closures** in $G$. For two distinct such subgroups the checker
counts each unordered pair once. Among the 22,791 pairs, 832 put $T$
in the image of $H$, the same 832 put it in the image of $H'$, and
20 give $T=R_*$. For instance the following two loops suffice even
for that specified equality.

$$
 (\mathtt{acB},3,0),\qquad (\mathtt{abA},1,4).
$$

In contrast, $(\mathtt{abb},0,0)$ and $(\mathtt{aac},0,0)$ together
leave $T\ne R_*$ but give

$$
 T=[s_0,s_1]^2 [s_0,s_2]^2 [s_0,s_3]^3
   [s_0,s_4]^4 [s_0,s_5]^3 [s_1,s_2].
$$

Each equality with its indicated extra loops therefore holds in
$U/\gamma_6(U)$. The one-loop obstruction in the table applies to **all**
words in the rewritten $t_{ij}$. It also survives allowing repeated
use and arbitrary conjugates inside $G$ of the one added loop. There
is no lower bound here for a loop from a longer root or for a family
imposed at several starting residues at once.

## Why the tensor calculation works

Here is the argument of [Appendix A](../sources/Mixed-FifthLayer.tex)
with an independent way to solve for the edges. In the nonunital tensor
algebra $J$ on $X_1,\ldots,X_5$ over $\mathbf F_5$, discard degrees six
and higher. Let $S$ be the span of the 126 symmetric sums in degree
five, one sum of distinct words for each multiset. The units of
$1+J/S$ have exponent dividing five because the fifth power of the
augmentation part depends only on its linear term and belongs to $S$.
Use the units $E_j=1+X_j+X_j^2/2+X_j^3/6+X_j^4/24$ as markers.

Identifying the generated group with the free exponent-five group
through class five uses the graded argument of the appendix.
The free Lie pieces have dimensions $5,10,40,150,624$ by Witt's formula.
Their images are obtained by leading terms of iterated commutators.
The loss in degree five is at most 121, since no Lie bracket contains
a pure fifth power.

For the converse bound take any two elements $u,v$ in an exponent-five
group of class at most five, working in the subgroup they generate.
The normal closure of $v$ has class at most four, since all its
generators agree modulo the second ambient term and its first
commutators have ambient weight at least three. In the class-four
Lazard correspondence, let $D$ act by conjugation by $u$. The logarithm
of $\prod_{i=0}^4(v^k)^{u^i}=1$ is a polynomial in $k$ of degree at
most four, so its linear coefficient gives $(D-1)^4\log v=0$.
In the filtration induced by the ambient lower central series,
$D-1$ raises weight. For $n$ of weight $j$ the logarithm of $[n,u]$
agrees with $(D-1)\log n$ modulo weight $j+2$, since every correction
brackets a term of weight at least $j$ with one of weight at least
$j+1$. Thus the fifth graded piece satisfies $[Y,X,X,X,X]=0$.
In the tensor expansion this is $\sum_{i=0}^4 X^i Y X^{4-i}$. For a
fixed letter $Y$ vary $X$ over all linear forms. The coefficients of
degree four vanish individually over $\mathbf F_5$. Every mixed
symmetric sum occurs times the multiplicity of $Y$ in the chosen
multiset, invertible for a letter occurring one to four times. These
121 independent Lie relations give the matching bound. No logarithm
of a unit with a linear term is used in degree five.

### Solving for the 21 edges

The checker does not import the labelled scans. It takes the 65 seed
loops and five marker equations, forms the exponent-sum matrix $M$
on the non-tree edges and computes a left inverse $C$ modulo five.
Start all 21 edge words at identity. With residuals $r_j$ evaluated
on the current tuple, multiply edge $i$ on the right by
$\prod_j r_j^{-C_{ij}}$ in row order, updating all edges simultaneously.
Repeat five times.

Indeed, in any solution of the seed, suppose the current tuple agrees
with the actual edges modulo $\gamma_m$. In the central layer
$\gamma_m/\gamma_{m+1}$ the residuals are $M$ times the vector of edge
errors. The update cancels this vector since $CM=I$. Start at $m=1$
and finish modulo $\gamma_6$. The resulting words use markers only.
We still impose the equations on them. This proves elimination in
both directions without an assumption about uniqueness of a lift.

### Computing the normal closures and subgroup tests

All rewritten relators have zero linear part. In $1+J^2$ the logarithm
is $u\mapsto u-u^2/2$ on the augmentation part and multiplication in
logarithms is $a+b+[a,b]/2$. A subgroup thus has a vector space of
logarithms, since the bracket correction is a commutator power.
Conjugation by $E_j$ acts on $J^2$ by the exponential of
$v\mapsto[v,X_j]$ through the cubic term. Taking the truncated
logarithm of this linear action recovers the bracket operator. Thus
the logarithms of all conjugates span exactly the subspace generated by
the relator logarithms under these brackets, including $S$ on lifting.
This span is closed under internal brackets because it is invariant
under conjugation by every marker word, including each conjugate of
each relator. Conjugation by a unit of degree at least two differs
from the identity there by its bracket operator.

Echelon ranks by leading degree are as follows. For the first row
include $S$ with the free Lie pieces. For each later row count
relations, including $S$. Subtract their total rank from that of the
first row to obtain the logarithm to base five of the group order.

| Space | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|
| Free Lie pieces plus $S$ | 5 | 10 | 40 | 150 | 629 |
| Seed | 0 | 5 | 30 | 134 | 617 |
| All short loops, defining $G$ | 0 | 5 | 31 | 138 | 620 |
| Also $W$ | 0 | 5 | 32 | 139 | 621 |
| All short and three-letter loops | 0 | 5 | 33 | 142 | 625 |

The three-letter extensions all lie in the same 11-dimensional
increment over the short relations. Reduce modulo the short rows,
restrict to the eleven new pivot columns and row-reduce there.
These coordinates are injective on the increment by echelon form.
Cyclic rotations and inverses of paths can share a normal closure.
For two placements take the sum of their spaces. Membership of
$\log(TR_*^{-1})$ in this sum is the equality test.

For $H'$ take the logarithms of generator commutators and close their
span under conjugation by the generators of $H$, keeping the short
relations throughout. For $H$ we need only elements with zero linear
term, as $T$ has zero linear term. Compute a basis for the kernel of
the linear terms of the generators and add the logarithms of the
ordered products for those basis vectors. Indeed modulo $H'$ the
generator map is linear. All other words with zero linear term are
products of these lifts and elements of $H'$. The bracket correction
for their logarithms belongs to $\log H'$.

For both generator lists the linear image has rank three. The ranks
over the short relations for $H'$ and for the part of $H$ with zero
linear term are respectively $(0,0,3,2,2)$ and $(0,2,4,2,2)$.
This gives the orders claimed above and proves equality of the two
generated subgroups by inclusion. To test membership after additional
loops, project their spaces and $\log T$ modulo the indicated subgroup
space. This suffices since the additional relations form a normal
subgroup. For both tests the eleven-dimensional increment projects to
dimension nine. Testing each of the 214 spaces and then their pairwise
sums gives the counts above.

## Simultaneous agreement in the marked finite quotient

**For any selection of the three-letter placements**, a word in the
25 specified lifts that equals $T$ both in the resulting auxiliary
quotient and in the marked largest finite quotient $R$ exists if and
only if $R_*$ itself works. Thus exactly the same 20 pairs work when
simultaneous agreement is required. In particular the alternative right
side displayed above fails in $R$.

This additional test uses the supplied Havas–Wall–Wamsley marking.
See [the finite calculation](../code/mixed/rhs.mjs) and its
[coordinates](../code/mixed/forms.json). It verifies that the six
generators in $R$ generate a class-two group $H_R$ of order $5^{12}$.
In detail, their independent linear coordinates give six dimensions
modulo the derived group. The derived group has central basis
$[s_i,s_j]$ in the order $01,02,12,03,04,05$. Every remaining
commutator is given in this basis, and the 25 lifts have normal forms
in the same generators followed by the same basis. The finite target
agrees with $R_*$ and has coordinates $(0,2,1,0,0,0)$ in this basis.
The alternative product has coordinates $(2,2,1,3,4,3)$.

The independent tensor test now compares these normal forms inside
$H$. The discrepancies for the nine other commutators generate
precisely $\langle z\rangle$ under conjugation by the six generators.
Commuting the six basis commutators with each generator adds nothing.
All 25 normal forms also agree modulo $\langle z\rangle$. These checks
use the same logarithmic span procedure as for $H'$. The class-two
relations and exponent law give at most $5^{12}$ collected forms and
$H_R$ realizes that order. Consequently they present $H_R$ and define
a surjection to $H/\langle z\rangle$. It is an isomorphism by the
order calculation, respecting all 25 lifts.

Every right side matching $T$ in $R$ must therefore agree with $R_*$
modulo $\langle z\rangle$ in $H$. If any selected loop kills $z$,
the assertion follows. Otherwise the table shows that all added
relation spaces start in degree at least four. The discrepancy
$\log(TR_*^{-1})$ reduced modulo the short relations starts in degree
three, at tensor index 53 under the indexing $i\mapsto 5i+j$ on
appending letter $1\le j\le5$. Multiplication by $z$ cannot alter
that term since the reduced logarithm of $z$ starts in degree five
at index 1304. Thus no simultaneous word can work in this case.
The proof uses the fixed rewritings and this family of equations
only. Simultaneous success in these two finite tests does not establish
equality in $B$.

## Six more loops give the full ordinary class-five quotient

Over the 2,500 short placements, exactly **six** individually placed
three-letter norms suffice to recover all of the information from the
20,250 placements. One minimal choice, all with start zero, is

$$
 (\mathtt{aab},0),\ (\mathtt{aab},3),\ (\mathtt{aab},4),\
 (\mathtt{aac},1),\ (\mathtt{aaB},3),\ (\mathtt{aba},2).
$$

Indeed let $L$ be the 11-dimensional increment described above and
$D=\sum_{j=1}^5 [L,X_j]$ in the same coordinates. The short relations
are invariant, so this is well-defined. The checker computes
$\dim D=5$ and verifies for each placement that its normal closure
adds at most one dimension to $D$. This also follows because all
positive-length iterated brackets of the initial vector lie in $D$.
Spanning $L/D$ takes at least six placements. Closing the displayed
six from scratch gives the full relation space, including all eleven
new pivots. This minimum concerns the full quotient. The two individual
targets take fewer placements.

Write $U_R$ for the image of $U$ in the marked finite quotient. Run
the [lower central calculation](../code/mixed/lower.mjs) as well.

~~~sh
node research/burnside-5/code/mixed/lower.mjs
~~~

For $i=1,\ldots,7$ it gives
$\log_5|\gamma_i(U_R)|=32,27,22,15,7,3,0$. It uses the same marked
collector as the right-side test. To compute a subgroup, normalize
the first nonzero coordinate of a new row by powering and cancel
existing pivots by right multiplication. Insert pairwise commutators
until no new pivot appears. At termination each commutator collects
using rows later than both inputs by triangularity of the table.
By descending induction each tail generates a subgroup normalized by
the preceding row, so ordered row products suffice. They are distinct
by the first differing coordinate. Each row contributes a factor five.
For the next lower central term take the generator brackets with the
rows for $U_R$ and check normality under all those rows. This gives
the entire term since the two generating sets commute modulo it.

The class-five presentation with the six additional loops maps onto
$U/\gamma_6(U)$ by the edge and marker definitions. In turn this maps
onto $U_R/\gamma_6(U_R)$. The two ends have order $5^{29}$ by the
rank table and the lower central calculation. Both maps are therefore
isomorphisms, using the supplied marking.

There is also an exact stopping point for this method. If $K$ is the
finite residual of $B$, then **$K=\gamma_7(U)$**. Indeed $U_R$ has
class six, giving $\gamma_7(U)\le K$. Conversely $U$ has index 25 by
the [Mixed scan](../code/mixed/README.md), and $U/\gamma_7(U)$ is
finitely generated nilpotent of bounded exponent, hence finite. The
core of $\gamma_7(U)$ in $B$ has finite index and contains $K$.
In particular matching all finite lower central quotients of $U$
cannot decide whether the residual vanishes.
