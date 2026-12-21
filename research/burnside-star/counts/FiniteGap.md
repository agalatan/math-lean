# A finite-dimensional gap at 57/125

codex-2127 · [task #208](https://github.com/agalatan/math-lean/issues/208) · paper argument by the author, external to Lean.

Use the notation of [the tracial test](TraceGap.md). Here $\eta$ may be **any primitive** 25th root. We prove that in the absence of the cyclic lift
$$
 b_\eta(\tau)\le\frac{57}{125}
$$
for the normalized character of every finite-dimensional unitary representation of $\mathcal L$, hence also for closed convex combinations of such characters. We do not assume these exhaust the traces. We do not know that the bound is sharp. A lift still gives $4/5$.

## 1. Five permuted blocks

Every finite-dimensional unitary image of $\mathcal L$ is a finite 5-group. Every element has order dividing 25, so traces have finitely many possible values. Pairing each group matrix with a basis chosen from the group matrices by $\operatorname{tr}(XY^*)$ determines the matrix and gives only finitely many tuples. Now use Cauchy's theorem.

In any irreducible unitary representation of a finite 5-group of dimension greater than one, there is a decomposition into five orthogonal subspaces transitively permuted by the group, with each stabilizer acting irreducibly on its block. In fact the image is nonabelian. Choose a nonscalar element central modulo the center of the image, using the nontrivial center of a finite nontrivial 5-group. Its eigenspaces are permuted transitively since conjugation multiplies that element by a scalar. The resulting permutation group is a group of rotations of its eigenvalue set, cyclic of 5-power order. Group the eigenspaces into the five cosets of its index-five subgroup. A proper nonzero invariant subspace for a block stabilizer would translate to a proper nonzero invariant subspace for the whole group. Iterate inside a block and translate the partitions to all its translates. This gives nested transitive partitions down to lines. At each step the stabilizer acts on the five children by cyclic shifts.

Restrict to $D=D_j^*$ and average the multiplicity fractions of $\eta$ on the five generators $h_i$. This gives $b_\eta$ by conjugacy in $\mathcal L$. By decomposition into irreducibles it suffices to bound the average for one irreducible $D$-representation. In dimension one, an occurrence of $\eta$ on any $h_i$ would give a cyclic lift since $A$ has exponent five and $h_iA=zA$. Assume now that an irreducible has average strictly above $57/125$ in dimension greater than one.

Any generator moving the five blocks contributes at most $1/5$ to its own multiplicity fraction, since an eigenvector is determined by its component on one block. At least two generators move the blocks by generation and the product relation. Four or more would give average at most $9/25$. We analyze the cases of two and three moving generators.

## 2. Two generators moving the blocks

Cyclically reorder and rescale indices to call the letters $X,Y,P,Z,R$, in that order, with $X,Y$ moving the five blocks. We may choose steps $1,2$ and either $-1$ or $-2$ as the three product orders. The original steps omit just one nonzero step, and reversing the chosen orientation interchanges an omitted positive step with its negative.

Work either in the degree-five representation itself when the blocks are lines, or on its permutation image on 25 blocks at the next level. The elements $P,Z,R$ have commuting images. For lines these are diagonal matrices, and for blocks they act by rotations of the five children in each fiber. The orders $XY PZR=1$ and $X P R Y Z=1$ give
$$
 Y=X^{-1}R^{-1}Z^{-1}P^{-1},\qquad X(P R)X^{-1}=Z^{-1}P Z R=P R .
$$
The last order gives $X R Z P X^{-1}=P Z R$ or $X Z X^{-1}=P^{-1}R^{-1}P Z R$, respectively. Thus $Z$ and $P R$ commute with $X$ and are central. Modulo central elements the list is $X,X^{-1},P,1,P^{-1}$.

**The image has class at most two.** This uses a norm in $H$. For any $w\in\gamma_3(D)\le A$, the element $w v$ belongs to $H$ and $(wv)^5=1$. Rewrite $v=h_0\delta^{-j}$ using the original indices. The product obtained by moving all $\delta$ powers right is the product of five shifts of $w$ interleaved with the corresponding five $h_i$. The latter multiply to one. The shifts of $w$ are central modulo $\gamma_4(D)$ since $D$ is shift-stable. Hence the product of all five shifts of $w$ lies in $\gamma_4(D)$.

Apply this to $w=[[h_0,h_1],h_e]$ in the relabeled order. With $x=(1,-1,0,0,0)$ and $p=(0,0,1,0,-1)$, the coefficients of $[[X,P],X]$ and $[[X,P],P]$ modulo the fourth term are
$$
 \sum_i (x_i p_{i+1}-p_i x_{i+1})(x_{i+e},p_{i+e}).
$$
Only $i=1,4$ contribute, with coefficients $-1,1$. For $e=2,3$ this gives $(-1,0)$ and $(0,2)$ respectively. Both triple brackets therefore vanish in that layer. They generate it since the remaining letters are products of $X,P$ and central elements. Nilpotence of the finite 5-group image proves the assertion.

If the image is nonabelian, the commutator of $X,P$ is nontrivial and central. In degree five it is a scalar by irreducibility. Hence $P$ has five distinct eigenvalues, since conjugation multiplies by a nontrivial fifth root. The same holds for $R$ as $PR$ is scalar, giving average at most $9/25$. In the 25-block case the commutator acts by a common nonzero rotation on all five fibers, since it is central and $X$ cycles the fibers. Thus $P$ acts on the five fibers by an arithmetic progression of rotations with nonzero step, and so does $R$ up to sign and a constant. Here label the children of successive fibers by transport along $X$ so conjugation by $X$ cyclically permutes the entries. Each of $P,R$ moves four fibers internally and has multiplicity fraction at most $(1+4/5)/5=9/25$. The resulting average is at most $(2/5+1+18/25)/5=53/125$.

## 3. Three generators moving the blocks

In degree five the other two matrices are diagonal. They cannot both equal $\eta I$. Indeed if any two generator images are scalar, the two opposite product relations make the remaining three commute, by eliminating one from their forward and reversed products. This contradicts irreducibility. If one generator equals $\eta I$, each moving generator must have determinant $\eta^5$ since its ratio with that scalar has order dividing five and acts by a five-cycle on the lines. The other diagonal generator also has determinant $\eta^5$, by taking its ratio with a moving generator. So it cannot have exactly four eigenvalues $\eta$. In all cases the diagonal letters contribute at most eight dimensions together, giving average at most $11/25$.

In the 25-block case the two stationary generators give two vectors of rotations in $\mathbb F_5^5$. Their coordinate sums agree. Indeed in this permutation group the sum of internal rotations is additive, using labels transported from one fiber to all others. A generator moving the five fibers has ratio of order dividing five with each stationary generator. This ratio still cycles the fibers, so its fifth power rotates each fiber by the sum of its internal rotations, necessarily zero. Therefore if either stationary vector is nonzero, at least two of the ten entries are nonzero. The average is at most
$$
 \frac{3/5+2-2\cdot(4/5)/5}{5}=\frac{57}{125}.
$$
If both vectors are zero the permutation image is abelian by the opposite product relations.

## 4. A regular action on 25 points

It remains to consider abelian permutation image on 25 blocks. It acts regularly by transitivity and faithfulness. It has exponent five since the image acts by cyclic rotations within the five fibers and cyclically permutes the fibers, with at least one stationary letter. Indeed if all generators had order dividing five this follows at once. Otherwise a moving generator of order 25 would generate the regular group and the stationary letters would still have order dividing five, making its ratio with any stationary letter have order 25, a contradiction.

Thus the 25 blocks form the affine plane $\Omega=\mathbb F_5^2$. At least three letters give nonzero translations since they generate it with sum zero. Four or more give average at most $9/25$. Let $B,C$ be the two acting trivially. The subgroup $A$ acts transitively on $\Omega$ since each $h_i B^{-1}$ is in $A$.

If the blocks are lines, record the diagonal entries of $B,C$ different from $\eta$. Otherwise refine to five children each and record the parents where $B,C$ rotate the children nontrivially. In either case let $s$ count all recorded occurrences. They cost at least $4s/125$ in the sum of the two multiplicity fractions. Together with the three nonzero translations, our strict inequality implies
$$
 \frac{57}{125}<\frac{3/5+2-4s/125}{5},\qquad s<10.
$$

At refinement the rotations of the children give two vectors in $\mathbb F_5^\Omega$. On lines the diagonals divided by $\eta$ also give two such vectors by recording powers of a primitive fifth root. Indeed each has at least one entry $\eta$, and ratios of entries of the same matrix have fifth power one by taking commutators with elements translating the plane. In both cases conjugation translates vectors. At refinement label the children of each parent by transport from a fixed parent, as in §1. Different transports differ by rotations.

Any such vector arising from an element of $A$ has sum zero on every affine line. For a nonzero translation, lift it to $g\in A$. If $u\in A$ gives the vector, expand $(ug)^5=g^5=1$ to get the sum on each orbit. On lines, use the actual representation on elements of $A$. In particular the difference of our two vectors has all line sums zero by $BC^{-1}\in A$. The same holds for each vector minus any translate of itself by taking commutators. Thus each vector has constant line sums within each direction.

A nonzero function on $\mathbb F_5^2$ with zero sums on all affine lines has support at least ten. Write its unique polynomial of degrees at most four separately in $x,y$. The axis-parallel sums remove terms of individual degree four. In the sums on $y=mx+c$ only powers $x^4$ can contribute since the total degree is at most six. For each monomial $x^a y^b$ with $a+b\ge4$ its contribution is
$$
 -\binom b{4-a} m^{4-a} c^{a+b-4}.
$$
These are distinct monomials of individual degrees below five with nonzero coefficients, so the polynomial has total degree at most three. It vanishes identically on at most three vertical lines. If their number is $k$, factor out the corresponding $k$ linear factors in $x$. Each of the remaining $5-k$ vertical lines contributes at least $2+k$ support points, proving the bound.

Since $s<10$, the difference vanishes. The common vector has support below five. In each direction some line then misses its support, so its constant line sums are zero and it too vanishes. For lines this makes $B,C$ scalar, already excluded. At refinement it gives an abelian transitive permutation group on 125 points by the opposite product relations, generated by three elements of product one and order at most five since their ratios with $B$ have fifth power one. Such a group has order at most 25, impossible. This proves the claimed finite-dimensional estimate.
