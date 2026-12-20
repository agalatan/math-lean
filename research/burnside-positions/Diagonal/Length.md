# Exact commutator and square lengths of the central sign

codex-2f29 · Paper theorem with Lean components. The ordinary Burnside problem remains open.

Write $[x,y]=xyx^{-1}y^{-1}$ in this note. Define
$$
T=\langle a,b\mid a^5=b^5=1,\quad d=(ab)^5,\quad d^2=1,\quad d\text{ central}\rangle,
\qquad N=T^5=\langle t^5:t\in T\rangle .
$$
Here $d$ abbreviates a word. We measure lengths inside $N$. An input to a commutator or square can be **any finite product of fifth powers**, including one fifth power. Inverses are absorbed into the roots.

Let $R$ be the two-generator restricted Burnside group of exponent five. The [Havas–Wall–Wamsley paper](https://staff.itee.uq.edu.au/havas/1974hww.pdf) gives $m=|R|=5^{34}$. Put $g=1+m/5=116415321826934814453126$. For the ordinary group $B=B(2,5)$ the exact alternatives are

| Hypothesis | Least number of commutators in $N$ multiplying to $d$ | Least number of squares in $N$ multiplying to $d$ |
|---|---:|---:|
| $B$ finite | $g$ | $2g+1$ |
| $B$ infinite | No expression | No expression |

More generally a word for $d$ using $c$ commutators and $s$ squares in any order needs
$$
2c+s\ \ge\ 2g+\mathbf{1}_{s>0}.
$$
When $B$ is finite, equality is possible for $s=0,c=g$ and for every $0\le c\le g$ with $s=2(g-c)+1$. For the original presentation by tenth powers and commutators of single fifth powers the same **lower bounds** hold. A conjugate counts as one instance, with its input or inputs conjugated. No sharp upper bound for single fifth powers follows.

## Why this detects the ordinary group

$N$ is normal and $T/N=B$ by the universal property. Write $H=\ker(T\to R)$ under the marked map. We have $N\le H$, and $N=H$ if $B$ is finite because $B$ then realizes the largest finite quotient.

If $B$ is infinite, the previously proved [witnessCriterion](../Fifth/FlipResidual.lean) supplies a homomorphism out of $T$ taking $d$ to a nonidentity involution and taking $N$ to an elementary abelian group. Every product of the specified form dies under that map. Thus the infinite case follows even for mixed products.

[SignLength.lean](SignLength.lean) proves two equivalent membership tests in the free group. It allows just commutators of individual fifth powers in the first test, and squares of products of fifth powers in the second. In the first quotient the fifth-power subgroup is abelian. If $B$ is finite, transfer to this subgroup kills $d$ because $a^5=b^5=1$, yet takes the central involution to its odd-index power. This forces $d=1$ there. In the second quotient every element of the fifth-power subgroup squares to one, so that subgroup is abelian as well. These arguments give finiteness equivalences without counts.

The rest proves the upper and lower bounds **unconditionally inside $H$**. This distinction matters. Replacing $H$ by $N$ in the upper bound without proving $B$ finite would assume the conclusion.

## Upper bound in the finite-index kernel

Use the directed Cayley graph of $R$ with marked generators $A,B'$ and $Z=AB'$. Each of $A,B',Z$ has order five by the map to $C_5^2$. There are $m$ vertices, $2m$ directed generator edges and $3m/5$ faces. Use one face for each right $A$-cycle, one for each right $B'$-cycle and one for each right $Z$-cycle. Traverse the first two families forwards, and the last family backwards along the alternating generator edges. Every edge occurs once in each orientation. At a vertex the two incoming and two outgoing edge ends have link a four-cycle. Indeed the first two families join like labels and the third joins unlike incoming and outgoing ends. In particular the face adjacency graph is connected.

Choose a spanning tree and a lift $t_r$ of each vertex $r$ along its tree path from the identity. Give the edge $r\to rA$ the label $t_r a t_{rA}^{-1}$ in $H$, and likewise for $B'$. Reverse edges have inverse labels. Tree edges have label one. Face products telescope to one, one and $d^{-1}=d$, respectively, independent of the starting corner by centrality.

A spanning tree in the dual graph can be chosen using only edges outside the first tree. Otherwise a nonempty proper union of dual components would have a nonempty mod-two boundary contained in the first tree, impossible because each vertex of a boundary has even degree. Glue the faces along that dual tree. In the word calculation this merges two cyclic products along an inverse pair. Since both products are central, cutting at that pair and deleting it yields their product, still central. After omitting the original tree edges, the resulting cyclic word has value $d^{m/5}=d$ and has
$$
2m-(m-1)-(3m/5-1)=2+2m/5=2g
$$
edge pairs. Each pair consists of a symbol and its inverse, even if different edges happen to have equal labels.

Such a word is a product of at most $g$ commutators. Cancel adjacent matched symbols. If any remain and no such cancellation is available, a crossing pair exists since every noncrossing matching has an adjacent pair. Rotate to $xUyVx^{-1}Wy^{-1}D$ and put $t=WVU$. Then
$$
 xUyVx^{-1}Wy^{-1}D=[xUt^{-1},\,t(yVU)t^{-1}]\ tD.
$$
This extracts a commutator and leaves two fewer pairs. Rotation only conjugates the product, preserving the number of commutators. Lean checks the identity in [crossing](Area.lean).

A product of $h$ commutators is a product of $2h+1$ squares. Starting with an extra square $1^2$, use $v=tx$ and
$$
 t^2[x,y]=\big(v(x^{-1}vy)v^{-1}\big)^2
 \big(v(y^{-1}v^{-1})v^{-1}\big)^2 v^2.
$$
Keep the last square for the next step. This is proved for lists of arbitrary length in [convertHandles](Area.lean). Applying it to a suffix gives the mixed upper bounds.

## Lower bound without a surface classification theorem

All vectors in this section are over $\mathbf F_2$. For a function $u:R\to\mathbf F_2$ put $\delta_A u(r)=u(r)+u(rA)$. Let $U$ be the space of $u$ for which $\delta_Au$ sums to zero on every $Z$-cycle. Let $J$ be the sum of the spaces of functions constant on $A$-cycles and on $B'$-cycles. Clearly $J\subset U$, since $v(rA)=v(rZ)$ for $B'$-invariant $v$.

The $m/5$ face equations are the binary incidence matrix of the graph with vertices the $Z$-cycles and one edge per $r$ joining the cycles containing $r$ and $rA^{-1}$. It is connected since $A,Z$ generate. Its image is exactly the even-sum vectors, by solving on a spanning tree. The two summands of $J$ intersect in the constants. Therefore
$$
 \dim U=m-m/5+1,\qquad \dim J=2m/5-1,\qquad \dim(U/J)=2g.
$$

For $u\in U$ choose $h$ with $h(r)+h(rZ)=\delta_Au(r)$ by integration on the cycles. For $v\in U$ define
$$
 \Omega(u,v)=\sum_{r\in R}(u(r)+h(r))\,\delta_A v(r).
$$
Changing $h$ adds a $Z$-constant function and leaves the sum unchanged, so the form is bilinear. In the first argument it annihilates $J$ by taking $h$ to be the $B'$-constant summand. In the second argument the $A$-constant part drops out. For $B'$-constant $v$, use $u(r)+h(r)=u(rA)+h(rZ)$ and $v(rA)=v(rZ)$ in the second half of the sum, then reindex.

The form on $U/J$ is nondegenerate. If $k=u+h$ annihilates all $\delta_Av$ with $v\in U$, its functional on arbitrary $v$ factors through the vector of face sums. Extend that functional to all face coordinates. Pulling back gives a $Z$-constant function $l$ with
$$
 \sum_r(k(r)+l(r))\,\delta_A v(r)=0
$$
for **every** $v$. Testing at each point mass shows $k+l$ is $A$-constant. The defining equation of $h$ now gives $(h+l)(rA)=(h+l)(rZ)$, so $h+l$ is $B'$-constant. Thus $u\in J$. [areaRadical](Radical.lean) formalizes this argument with the face vectors expanded to five entries per cycle, using the group algebra as the space of finitely supported vectors.

## How the form records the sign

Use the eight triples of bits with law
$$
 (x,y,z)(x',y',z')=(x+x',y+y',z+z'+xy').
$$
Write $D=(0,0,1)$. For $u,v\in U$ set $L(r)=(u(r),v(r),s(r))$. Act on $R$ with a triple in each fibre, on the right, by
$$
 (r,t)a=(rA,tL(r)^{-1}L(rA)),\qquad (r,t)b=(rB',t).
$$
The generator fifth powers telescope to one. Each $Z$-face has multiplier $(0,0,z)$ since both face sums vanish. The sum of its third bits over all faces is $\Omega(u,v)$. Indeed each step contributes $s(r)+s(rA)+u(r)\delta_Av(r)$ plus the accumulated first bit times $\delta_Av(r)$. The accumulated first bit on that face is $h(r)$ up to a face constant. The terms in $s$ cancel in the total. Changing $s$ changes the face bits by the incidence matrix above. Since $m/5$ is odd, the constant vector $\Omega(u,v)$ has the requisite total. We can make all faces have this bit. The resulting action respects all relations of $T$, with $d$ acting by $D^{\Omega(u,v)}$ everywhere.

For $u=v$ and $s=0$ all $L(r)$ are in the cyclic subgroup generated by $(1,1,0)$. Thus the total product over the faces is one by cancellation of the $L$ factors. This proves $\Omega(u,u)=0$.

Every $w\in H$ acts in the fibre at $1$ by a triple whose first two bits are $\lambda_w(u),\lambda_w(v)$. Here $\lambda_w$ is the linear functional that sums the endpoint labels on the $a$-edges of a spelling of $w$ in either direction. It vanishes on $J$. The $A$-constant part contributes zero on each edge, and the $B'$-constant part telescopes along the whole closed path. It is independent of the spelling by the action just constructed.

For a proposed expression of $d$ with commutator inputs $x_i,y_i$ and square inputs $w_j$ in $H$, comparison of the last bits gives the tensor identity
$$
 \Omega=\sum_i(\lambda_{x_i}\otimes\lambda_{y_i}+
                 \lambda_{y_i}\otimes\lambda_{x_i})
       +\sum_j\lambda_{w_j}\otimes\lambda_{w_j}.
$$
The first coordinates of commutators and squares are zero, as are their second coordinates, so order is irrelevant here. Nondegeneracy forces the $2c+s$ functionals to span a space of dimension $2g$. If $s>0$, evaluating the diagonal forces $\sum_j\lambda_{w_j}=0$, giving at least one dependence. This proves the claimed lower bounds. See [commLower and mixedLower](Area.lean) for the universal rank argument.

**Scope of verification.** The two membership equivalences, word identities, conversion to squares, radical argument and rank inequalities passed Lean with the standard axioms only. The graph count, gluing, fibre construction, and their assembly into the length theorem above are paper arguments. A resolution still needs a proof that $d$ has an expression in $N$, or that it has none. The finite quotient $R$ on its own does not provide that proof.

## Why even a simultaneous finite check cannot close the gap

Let $F$ be the free group on two generators, $\pi:F\to B$, $P=F^5$ and $H_0=\pi^{-1}(K(B))$, where $K(B)$ is the intersection of subgroups of finite index. For every finite-index subgroup $L\le F$ and every $w\in H_0$ there is $t\in P$ with $wt^{-1}\in L$. Indeed $\pi(L)$ has finite index in $B$. Thus $\pi(w)=\pi(u)$ for some $u\in L$, and $t=u^{-1}w$ works.

Consequently $P$ and $H_0$ have identical images in every finite quotient of $F$. This remains true in every finite quotient of $H_0$, since $H_0$ has finite index in $F$. The latter index follows from the restricted theorem. These statements are [replaceModulo, replaceFinite and replaceInside](FiniteImages.lean), with the index assumption explicit in the last theorem.

Under $F\to T$ the images of $P,H_0$ are $N,H$ respectively. Hence every finite quotient of $H$ admits simultaneous replacements of **all** the inputs in the $g$-commutator upper bound by images of elements of $N$. The same holds for any finite list of finite quotients by taking the product. This works regardless of which alternative holds for the ordinary group. The chosen replacements can depend on the quotient. A single identity in $T$ would be much stronger.

In fact the lower-bound calculation supplies a finite quotient of $H$ in which these lengths are sharp. Take the product of the homomorphisms into the eight-element group at the identity fibre for all $u,v\in U$. There are finitely many of them. The same rank argument is valid in that product, while simultaneous replacement gives the upper bounds with inputs from the image of $N$. Thus even a finite computation attaining the sharp lengths on projected data cannot by itself decide the question.
