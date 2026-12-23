# A sparse affine test for extension through one layer

Paper argument for the single comparison. We use $D=C_5*C_5$, the
simultaneous inversion $s$, and the marked projection $\pi:D\to R$.
Suppose $\pi(A)=\pi(C)=g\ne 1$, $H=AC^{-1}$ and
$\alpha=A s(A)^{-1}$, $\beta=C s(C)^{-1}$ are the two prescribed
palindrome fifths of radius eleven. For $n\ge11$ use the based groups
$$
 Q_n=\langle q^5:\ell(q)\le n\rangle,\qquad J_n=\langle Q_n,H\rangle,
 \qquad L_n=\langle H^5,H^j Q_n H^{-j}:0\le j<5\rangle .
$$
Thus $L_n\triangleleft J_n$ and $J_n/L_n$ has order one or five.
Simultaneous inversion acts trivially on this quotient since
$s(H)=\alpha^{-1}H\beta$. All these groups map trivially to $R$.

## 1. The local restriction

Use the incidence graph with point vertices $R$, centers for right orbits
of the factors, and edges from each point to its two centers. Consider
the eight edges from the two centers at $g$ to their neighbors
$$
 g a^i,\quad g b^i \qquad (i=1,2,3,4).
$$
Choose just four, one from each pair $i,-i$ of each color, to form $E$.
For a root $q$ read the path of $q^5$ from the identity. Let $k_E(q)$
be the number of traversals of edges of $E$ in either direction.
The choice of spelling can be fixed in advance. In particular one may
use the reduced syllable spelling of $q^5$.

Fix $\zeta\in\mathbb F_{16}^\times$ of order five. Then
$H\notin L_n$ iff there is a homomorphism
$$
 J_n\longrightarrow \mathbb F_{16}\rtimes\langle\zeta\rangle
$$
sending $H$ to $x\mapsto\zeta x$ and each $q^5$ to
$x\mapsto x+v_q$, subject to **all** the following restrictions.

* The translations of $\alpha,\beta$ are $1,\zeta^{-1}$, respectively.
* $v_q=v_{q^{-1}}=v_{s(q)}$.
* $v_q$ is a sum of at most $k_E(q)$ elements of
  $\{1,\zeta,\zeta^2,\zeta^3,\zeta^4\}$.

Thus roots with no such visit can be erased as variables. If either $q$
or $s(q)$ has just one visit, the allowed set has at most six elements.
One may discard the one-visit restriction to have only linear constraints.
This remains an exact test. The image of any such map is the whole
affine group of order 80 specified above, since $1$ and its translates
by the linear part generate the additive group of $\mathbb F_{16}$.

To prove sufficiency, the multiplier gives a character with $H$ mapping
to $\zeta$ that kills $L_n$. Conversely, assume $H\notin L_n$.
In the incidence graph on $L_n\backslash D$, put $P=L_nA$ and mark
the four edges at the corresponding two centers projecting to $E$.
Let $\lambda:L_n\to\mathbb F_2$ count marked traversals modulo two.
Paths in the tree project to paths in this graph. Cancellation of
backtracking and concatenation make this a homomorphism.

The sum of this edge labeling and its reflection is the coboundary of
the indicator of the three vertices consisting of $P$ and its two
centers. This uses $s(P)=P$ and distinct neighbors, the latter already
true in $R$. Hence $\lambda$ is $s$-invariant and for a fixed point
$L_n t$,
$$
 \lambda(t s(t)^{-1})=\mathbf 1_{L_n t=P}.
$$
Indeed follow $t$ and return along the reflected path. The basepoint is
outside the marked triple since $g\ne1$.

Write $T(l)=HlH^{-1}$. On $L_n$ define
$$
 \theta(l)=\sum_{j=0}^4\zeta^{-j}\lambda(T^j l).
$$
Then $\theta(Tl)=\zeta\theta(l)$, since $T^5$ is inner, and
$\theta(H^5)=0$ by the geometric sum. These identities define the desired
affine homomorphism by writing every element as $lH^i$.
The character $\theta$ is $s$-invariant because $s$ commutes with $T$
on the abelianization. In the identity
$$
 (H^j A)s(H^j A)^{-1}=T^j(\alpha)\,H^j s(H^j)^{-1}
$$
the last factor has $\lambda$-value zero since $\pi(H^j)=1$.
Thus $\lambda(T^j\alpha)$ equals one precisely at $j=0$ modulo five.
Replacing $A$ by $C$ gives one precisely at $j=1$, since $HC=A$.
This proves the two normalizations.

Finally the contributions along $H^j$ and its return in
$H^j q^5 H^{-j}$ cancel, since the middle path closes. Its five possible
starting points $L_n H^j$ give disjoint lifts of each visit to $E$.
At most one of the lifts of that visit traverses a marked edge.
This proves the bound by $k_E(q)$.

## 2. A linear obstruction for one step

Use formal generators $h$ for $H$ and $x_q$ for $q^5$.
For any relation $w$ in these generators form the row
$$
 D_w(v)=\sum_{x_q^{\pm1}\text{ in }w}
         \zeta^{\text{total exponent of }h\text{ before this occurrence}}v_q .
$$
A translation and its inverse coincide in characteristic two.
Requiring $D_w(v)=0$ for every relation forces the multiplier part
as well. In fact, for the distinguished symbol $x$ of $\alpha$, the row
for $w x w^{-1} x^{-1}$ is $(\zeta^{e(w)}+1)v_x$, where $e(w)$ is
the total exponent of $h$. This forces $5\mid e(w)$ as $v_x=1$.
For a finite presentation on these generators it suffices to take
the defining relators and these additional commutators with $x$.
Such presentations exist since $J_n$ is a finitely generated subgroup
of the free group $\ker\pi$. They may be obtained by a free basis change.

Delete the zero-visit variables and identify inverse and reflected
variables. These choices do not change between layers. Take the linear
row space $W_n$ of all $D_w$, augmented by the row imposing
$v_\beta=\zeta^{-1}v_\alpha$, where subscripts here name the symbols
for the two fifths. Let $P_n$ be the coordinate row space.
Rows of the prior stage extend by zero on the new coordinates. Then
$W_n\subseteq W_{n+1}$ and the exact extension condition on the old
linear solutions is to annihilate
$$
 W_{n+1}\cap P_n.
$$
This follows by extending a linear functional from the old coordinates
in $P_{n+1}/W_{n+1}$. In particular the stronger condition
$W_{n+1}\cap P_n=W_n$ would extend every old normalized solution.
The rank-four alternative itself survives iff the row selecting
$v_\alpha$ does not enter $W_{n+1}$. The analysis gives a sparse test
and no proof that this last obstruction is avoided at unbounded radii.

## 3. Palindromes and simultaneous edge choices

For a palindromic root $q=t s(t)^{-1}$ put $\mu(t)=q^2 t$.
Then $q^5=\mu(t)s(\mu(t))^{-1}$. Every reduced palindrome has such a
description, by halving the central exponent modulo five. The formula
for $\lambda$ used in §1 gives
$$
 v_q=\sum_{j=0}^4\zeta^{-j}
            \mathbf 1_{L_n H^j\mu(t)=L_n A}.
$$
At most one summand is present. In particular $v_q$ is independent of
the four edge choices and vanishes unless $\pi(\mu(t))=g$.
Even with arbitrarily many visits, its value is zero or a fifth root
of unity. Conjugation by an element of $J_n$ multiplies the translation
by a fifth root of unity, so the same restrictions on zero and nonzero
values apply to such conjugates.

We can also couple all sixteen choices of $E$. Fix a reference choice
and write $\varepsilon\in\mathbb F_2^4$ for the four switches between
opposite edges, giving $E_\varepsilon$. Use the same lifted paths for
every choice. For a turn $T$ of the projected path of $q^5$ through
either center at $g$, let $p_T(\varepsilon)$ be the sum modulo two of
the indicators of membership in $E_\varepsilon$ of its two edges.
Count occurrences separately. An edge to $g$ itself always has indicator
zero. Each $p_T$ is affine linear in $\varepsilon$.

Among the five lifts of the turn starting the path at $L_n H^j$, at
most one passes through the corresponding center at $P$. Indeed a lift
arriving there at the center must traverse its unique incident edge
projecting to the specified first edge of the turn. Set $c_T=\zeta^{-j}$
for this lift, or $c_T=0$ if none. This is independent of $\varepsilon$.
Both edges of a turn lifted to that center are tested together. Hence
$$
 v_q(\varepsilon)=\sum_T c_T p_T(\varepsilon)
     =v_q^0+\sum_{i=1}^4 \varepsilon_i v_q^i.
$$
This strengthens the single-choice visit bound by counting only turns
with opposite membership of the two edges. Since $v_q=v_{s(q)}$, one
may use the smaller of the two turn counts. A simultaneous linear test
uses five coefficients per variable and requires their vector to be
in the $\mathbb F_{16}$-span of the five-component coefficient vectors
of the $p_T$. The four switch coefficients are zero for palindromes.
Impose the linear equations of §2 on all choices with the same two
normalizations. Relaxing $c_T$ to arbitrary field elements in this
linear test preserves equivalence to $H\notin L_n$. The geometric
construction supplies all choices simultaneously, and evaluating any
one of them suffices for the converse.

## 4. Keeping the order of the four-edge readings

There is also a nonabelian version. Let $F$ be the free product of five
groups of order two, on involutions $x_i$ indexed modulo five. Let $r$
of order five shift indices by one, and put $P=F\rtimes\langle r\rangle$.
Eliminating $x_i=r^ix_0r^{-i}$ gives $P=C_2*C_5$. Choose the four
incidences at
$$
      ga^4,\quad ga^2,\quad gb,\quad gb^2.
$$
[Matrix.cpp](Matrix.cpp) checks that the paths to $A,C$ meet the two
centers at $g$ only on their last syllables, entering from $gb^3,ga$
respectively. Both ingress edges are unselected.

**Claim.** When $H\notin L_n$, there is an $s$-invariant epimorphism
$J_n\to P$ sending $H$ to $r$, $\alpha$ to $x_0$, $\beta$ to $x_4$
and each $q^5$ of the stage to a word in the involutions of length at
most the number of opposite-membership turns of §3. Every palindrome
fifth maps to an element of order dividing two. Conversely the
prescribed images of $H$ and the condition $Q_n\to F$ already imply
$H\notin L_n$, by projection to the cyclic factor.

Indeed, in the incidence graph on $L_n\backslash D$ consider
$P_i=L_nH^i A$. These five points are distinct. Their triples
consisting of a point and both centers are disjoint, since two points
projecting to $g$ at the same center must agree. Each triple is fixed
pointwise by $s$. Label its four chosen incidences by $x_i$ and all
other edges by the identity. Left multiplication by $H$ shifts the
labels by one. For a path starting at the basepoint representing
$y\in J_n$ and ending at $L_nH^i$, output the ordered product of
its labels followed by $r^i$. This is independent of the spelling by
backtracking in the tree. The shift rule proves multiplicativity.
Reflection changes each edge label by multiplying on the left and
right by the labels of its endpoints, where a vertex in the $i$-th
triple has label $x_i$ and other vertices have label one. These
insertions cancel in pairs along the path and both endpoint labels
are one, since the base and its five translates project to $1\ne g$.
This proves invariance.

The paths of $A$ and $C$ have trivial reading and end at $P_0,P_4$.
Following $A$ and then the translate by $H$ of the reversed path
of $C$ gives the asserted image of $H$. Going back along a reflected
path instead gives the single endpoint label for $\alpha,\beta$.
More generally, a palindrome fifth is $u s(u)^{-1}$ as in §3, so its
reading is a conjugate of the endpoint label. The turn bound follows
by cancelling two consecutive copies of the same involution at a
center. Only opposite-membership turns can contribute.

In particular, after imposing $H^5=1$, $\alpha^2=1$ and $s(y)=y$
for $y\in J_n$, the subgroup on $\alpha,H$ is a retract isomorphic
to $C_2*C_5$ whenever the rank is four. The necessity proof uses
the unknown lifts to $L_n\backslash D$. Reading just the projection to
$R$ does not determine the index $i$ of each contributing turn.
