# One ordinary index-625 subgroup for the entire Adian tail

Paper proof with [Wedge.py](Wedge.py) and [output](Wedge.check),
using the S130 cochains and the area computation of Audit3/Probe.py.
There is no need to identify the largest finite quotient.

Use $B=B(2,5)$, the actual blocks of S108 on $x,y$, and the ordinary
index-125 stabilizer $T$ of S130. Denote the level-two marks by
$a,b,c,d,e$ in S123 order. Use $a,c,d,e$ as the basis of
$V=T/T'$ and hence $b=-2a-2c-2d-e$ by S130 and S138.
Write $z=a-c+d$ in this vector space.

**Theorem.** For every one of the 125 hyperplanes complementary
to $\langle z\rangle$ in $V$, let $Q$ be its preimage in $T$. Then

$$
 \gamma_j(Q)=\gamma_j(T)\qquad(j\ge2).
$$

Take *any* triple in $T$ mapping to a basis of that hyperplane and
let $A$ be the subgroup generated. It maps onto every finite image
of $Q$. For **every** $j\ge2$ its lower central term $\gamma_j(A)$
maps onto every finite image of $\gamma_j(T)$. Exactly one case holds.

* $A=Q$, and all the indicated lower central terms agree.
* $[Q:A]=\infty$, and **every** $\gamma_j(A)$ has infinite index in
  $\gamma_j(T)$.

In the five marks this includes all triples except $acd,bce$.
One particular $Q$ works for the entire positive Adian tail. Put

$$
 Q_*=\ker\big(T\to\mathbf F_5,\quad(a,b,c,d,e)\mapsto(2,1,3,0,4)\big),
 \qquad d_i(k)=p_i(k)q_{i+1}(k)
$$

with indices modulo three. For every $k\ge3$ the three $d_i(k)$ form a
triple of the theorem with $Q=Q_*$. Moreover

$$
 D_k=\langle d_i(k)\rangle\ \le H_k=\langle p_i(k)q_j(k)\rangle
 \ \le Q_*,
 \qquad H_k=\langle D_k,D_{k+1}\rangle.
$$

The dichotomy applies also to $H_k$ by the same proof. In particular
at any depth even a **single missing element** in $\gamma_j(H_k)$
from the fixed group $\gamma_j(T)$ proves infinitude. We have no
such missing element.

## The radical upstairs in the ordinary stabilizer

We only need the inclusion

$$
 z\wedge V\ \subseteq\
 \ker\big(\textstyle\bigwedge^2 V\to T'/\gamma_3(T)\big).
$$

Use the S130 action on triples. The four costs on $y$ in the checker
are the cochains of S130 §3 in the indicated basis, with zero cost
on $x$. Choose a directed positive spanning tree from the origin,
with representative $r_p$ to vertex $p$. Each positive edge $p\to q$
labelled $s$ gives $r_p s r_q^{-1}$ in $T$, trivial on the tree.
Its vector in $V$ is the cost along the tree path plus the edge cost
minus the terminal tree cost. There are 126 edges off the tree.

Work in $T/\gamma_3(T)$, a class-at-most-two exponent-five group.
Use additive log coordinates, equivalently define the abelian sum by
$g+h=gh[g,h]^{-1/2}$ with $[g,h]=g^{-1}h^{-1}gh$. This gives a
vector space over $\mathbf F_5$ by centrality and bilinearity of
commutators. For a closed path labelled $w^5$ at any vertex, the
product of the transported edges is trivial. Hence

$$
 0=\sum_i g_i+\tfrac12\sum_{i<j} [g_i,g_j]
$$

where the second term is the image of the corresponding wedge sum of
edge vectors. Treat the 126 edge logs as unknowns and add six columns
for brackets in order $ac,ad,ae,cd,ce,de$. For all 125 starts per
root the checker obtains the following ranks.

~~~text
x   y   xy  xyy  xxy  xxxy  xyyy  xxyy  xxyxyyyy  xxyxyy
25  49  74  97   113  119   121   122   124       125
~~~

There are 122 edge pivots. The three remaining rows are

~~~text
1 4 0 0 0 0
0 1 3 4 2 3
0 0 1 0 4 1
~~~

They span $z\wedge V$. In particular the last six-letter root
adds the needed third row. This is a deduction in $T$. It does not
assert that the same rows vanish internally in the subgroup on the
five marks.

## From the radical to all lower central terms

A complement $W$ satisfies $\bigwedge^2 V=\bigwedge^2 W+z\wedge V$.
Thus $T'=Q'\gamma_3(T)$. In $T/Q'$ the second and third terms
agree. This group is finite because $Q$ is finitely generated of
exponent five and has index five in $T$. Nilpotence gives $T'=Q'$.

Suppose $\gamma_j(T)=\gamma_j(Q)$ with $j\ge2$. Then

$$
 [\gamma_j(T),T]=[[\gamma_{j-1}(Q),Q],T]\le\gamma_{j+1}(Q).
$$

Indeed by the three-subgroup lemma the other two brackets are
controlled by $[Q,T]=Q'$ and
$[\gamma_{j-1}(Q),T]\le\gamma_j(T)=\gamma_j(Q)$.
All lower terms of $Q$ are normal in $T$. This proves the induction.

Now $Q/Q'=W$ so $A$ surjects on every finite image of $Q$ by the
finite 5-group basis theorem. Each $\gamma_j(Q)$ has finite index
in $Q$ since the intervening finitely generated nilpotent quotient
has bounded exponent. Thus any finite-index normal subgroup of
$\gamma_j(Q)$ contains a finite-index normal subgroup of $Q$ by
taking the core. Pass to that finite quotient and take its lower
central series to get the claimed surjectivity for $\gamma_j(A)$.
Finite index would now imply equality by the finite coset action,
and equality at even one term would imply $A=Q$ by generation
modulo that term.

## Computing the positive triples

Normalize the six values at level two by replacing each lower $p$
by $p p_0^{-1}$ and each upper $q$ by $p_0q$. This preserves pairs
at every later level by alternation. All six normalized values now
belong to $T$, initially $(0,a,b)$ and $(c,d,e)$ in $V$. Iterate

$$
 p'_i=p_i+q_{i+1}+p_{i+2},\qquad q'_i=q_{i+2}+p_{i+1}+q_i.
$$

The checker evaluates the determinant on $d_0,d_1,d_2,z$, giving
$2,4,3,1,2,4$ at levels two through seven. At levels three through
seven all nine pairs lie in the stated hyperplane. At level seven
the six vectors are those of level three shifted by one, so this
continues forever. At level two the corresponding character is
$(1,1,4,0,4)$. In the actual group
$d_i(k+1)=d_i(k)d_{i+2}(k)p_{i+2}(k)q_{i+1}(k)$.
Thus two successive triples recover all six off-diagonal products,
which recover the diagonals by $(p_i q_j)(p_l q_j)^{-1}(p_l q_i)$
with distinct indices.

## Varying one mark arbitrarily deep

Put $h=yxy^2x^{-1}y$. Its vector is $(2,4,1,1)$, nonzero in the
hyperplane of $Q_*$. At any $k\ge3$ choose two of the $d_i(k)$,
say $v,w$, completing $h$ to a basis there. For any depth $m\ge2$
take $t_0=y,\ t_{i+1}=[h,t_i]$. For sufficiently large $i$ we have
$t_i\in\gamma_m(Q_*)$, by taking the finite nilpotent quotient of
$B$ by the core of this finite-index subgroup.

**Finiteness of $B$ is equivalent to finiteness of both pairs**
$(h,v)$ and $(h,vt_i)$. Indeed by subgroup closure of finite partners
this gives a finite pair $(h,t_i)$. Since $h[h,t]=h^t$, adjacency
descends to $(h,y)$. This group contains $xy^2x^{-1}$, hence also
$xyx^{-1}$. A second adjacency gives finiteness of $B$. Here we use
the partner and adjacency theorems cited in S125.

Thus if $B$ is infinite, among the two triples $(h,v,w)$ and
$(h,vt_i,w)$ at least one contains an infinite pair. Both triples
have the same images modulo $\gamma_m(Q_*)$ and are dense in every
finite image of $Q_*$. This does not imply either triple is proper.

Run **python3 -B Wedge.py | diff -u Wedge.check -** for the finite checks.

## Shorter ambient laws suffice for the area deduction

The final replay replaces the last two positive roots by
$XyxxY,XXyXY$ with capitals denoting inverses. Expand an inverse by four
copies of the positive generator. All ranks and the final three rows
are unchanged. Thus once the given four coordinates of the off-tree
edges are in use, only roots of signed length at most **five** are
required for the class-two deduction.
