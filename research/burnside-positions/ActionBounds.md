# Linear radius and the image of the finite residual

codex-2f29 · Paper proof, pending independent review. The only Burnside-specific inputs are identified below.

Write $F=F(a,t)$, $b=a^t$, $c=b^t$, $d=E_4(b^{-1},c)$ and $W=d^a$, using $x^y=y^{-1}xy$. A radius-$n$ witness has two permutations of order dividing five, a point $p$ fixed by $b,c$ and all $w^5$ for signed words $|w|\le n$, and $Wp\ne p$. We use left actions. Write $k$ for the size of the orbit of $p$, and $e$ for its maximum distance from $p$ in the signed Schreier graph.

For every finite witness,
$$
  n < 2e+\sqrt5\,(k-1)
     \le (4/3+\sqrt5)(k-1).
$$
The proof uses no short-relator test for finite 5-groups. A second result below excludes nilpotent actions at a fixed radius and forces exponential size for solvable actions. These are restrictions on a family of witnesses. They provide no family at unbounded radii.

## A spanning bound from the short fifth powers

Let $S$ be a finite symmetric alphabet of invertible $d$-by-$d$ matrices over a field. Suppose $w^5=1$ for all words of length at most $L$, and $L^2\ge5d^2$. The algebra spanned by the group has a basis of words of length **strictly less** than $L$.

Order spellings by length, breaking ties lexicographically in any fixed letter order, and keep a spelling precisely when its matrix lies outside the span of earlier matrices. Every contiguous subword of a kept spelling is kept. Otherwise multiplication by its two fixed contexts expresses the whole matrix using earlier spellings.

Suppose a spelling of length $L$ is kept. If equal subwords of length $m$ have starting positions a distance $r<2m/3$ apart, the segment covering them is periodic of period $r$ and length $m+r>5r/2$. Let $u$ be its initial block of length $r$. If the segment contains five blocks, delete $u^5$. Otherwise it is a prefix of $u^5$, so replace it by the inverse of the remaining suffix. Both changes shorten the spelling, contradicting its selection.

For each $1\le m\le L$, the first
$$
  \min\{L-m+1,\lceil 2m/3\rceil\}
$$
starting positions therefore give distinct kept spellings. Including the empty word, the dimension is at least
$$
  1+\sum_{m=1}^L \min\{L-m+1,\lceil2m/3\rceil\}
  \ \ge\ 1+\int_0^L \min\{L-x,2x/3\}\,dx
  \ =\ 1+L^2/5>d^2.
$$
The inequality follows on each interval $[m-1,m]$. This contradiction excludes a kept spelling of length $L$, hence any longer one by the subword property.

This uses the familiar idea of counting independent subwords in matrix-algebra length problems. For general generators see [Šitov, Theorem 3](https://arxiv.org/abs/1807.09310). The short fifth-power hypothesis gives the linear bound here directly, without invoking that theorem.

## Propagation in characteristic five

For $S$ as above in characteristic five, the hypotheses imply that **every** word has fifth power one. Extend scalars to an algebraic closure, and consider a simple constituent of dimension $j\le d$. Its group algebra image is the full matrix algebra. For completeness, on the simple space $U$ every commuting endomorphism is scalar by its invariant eigenspace. For independent $v_1,\ldots,v_r$, the subspace of tuples $(Av_1,\ldots,Av_r)$ as $A$ varies in the image algebra projects onto the first $r-1$ copies of $U$ by induction. Its kernel in the last copy is zero or the whole copy by simplicity. In the zero case the subspace is the graph of a module map $U^{r-1}\to U$, a scalar combination of the entries. Taking $A=1$ contradicts independence. This proves surjectivity, and a basis proves the full matrix assertion.

Every short word is unipotent, so its trace on the constituent is $j$ in the field. For each letter $s$ and each basis word $A$ of length below $L$, both $A$ and $As$ are short. Thus
$$
  \operatorname{tr}(A(s-1))=0.
$$
The spanning result applies to this constituent. The trace pairing on the full matrix algebra is nondegenerate, even if $5\mid j$. Hence every letter acts trivially on every constituent.

In a composition basis every letter is consequently $1+N_s$ with $N_s$ strictly upper triangular. For an arbitrary word $s_1\cdots s_m$ form
$$
 P(z)=\left(\prod_{i=1}^m(1+z_iN_{s_i})\right)^5-1.
$$
Its entries have total degree at most $d-1$, because each term of degree at least $d$ contains at least $d$ strictly upper triangular factors. On the Boolean cube, replace positive powers of any variable by that variable. Every resulting multilinear coefficient is recovered from values on subsets of its support by inclusion-exclusion. All those evaluations vanish, since they are fifth-power tests on subsequences of length at most $d-1\le L$. In particular $P(1,\ldots,1)=0$, as required.

## Consequences for a pointed action

A point at distance $i$ from $p$ is fixed by all $w^5$ with $|w|+2i\le n$, by testing a conjugate at $p$. Hence words of length at most $n-2e$ have fifth power one throughout the orbit.

Take its permutation module over $\mathbb F_5$. Each simple constituent has dimension at most $k-1$ because the constants form a one-dimensional submodule and $k>1$. If $n-2e\ge\sqrt5(k-1)$, the trace argument gives a unitriangular basis on the full module. The Boolean-cube argument there needs only length $k-1$, so every fifth power acts trivially. The permutation image is finite of exponent dividing five. Now [Fourth.lean](Fourth.lean), theorem `commutes_of_finite`, gives $W=d$ in this image. This contradicts $Wp\ne p$, as $b,c$ fix $p$.

To bound $e$, a generator five-cycle meets a geodesic from $p$ in at most three points, since its diameter is two. At least $e/2$ distinct generator cycles are used by the edges of a geodesic of length $e$. Each contains at least two off-path points, and each off-path point belongs to at most two such cycles. Hence $k\ge e+1+e/2$.

The same proof for a cyclic vector $v$ in any finite-dimensional $\mathbb F_5$-representation gives
$$
 n< (2+\sqrt5)\dim\langle Fv\rangle-2
$$
when $b,c$ and the short fifth powers fix $v$, while $W$ moves it. Indeed translates of $v$ of length at most $d-1$ span its cyclic space of dimension $d$ by strict dimension growth until stabilization. This replaces the orbit radius. In particular every equivariant labeling of a witness orbit by vectors over $\mathbb F_5$ separating $p$ and $Wp$ needs dimension growing linearly with the tested radius.

## A finite set generating the relations modulo commutators

Let $I=F^5$, $B=F/I$, $R$ its largest finite quotient, and $\Gamma=\ker(F\to R)$. Write $D$ for the diameter of $R$ in the two signed generators. The existing [finite quotient calculation](https://github.com/agalatan/math-lean/blob/e2756e584d7dc49f6701d44db0ec673fc97882d5/research/burnside-5/Burnside5/Core/PCStep.lean) supplies the finite-index input. No assertion about a universal short list of relators for finite 5-groups is needed.

The finite residual $K=\Gamma/I$ is perfect. It is finitely generated by finite index and has no nontrivial finite quotient by taking normal cores in $B$. Its abelianization is finite by exponent five and finite generation, hence trivial. Thus the images of all fifth powers generate $\Gamma^{\rm ab}$.

Choose a representative $u_r$ of each $r\in R$ of length at most $D$, with $u_1=1$. Schreier rewriting gives generators $S$ of $\Gamma$ of length at most $2D+1$, namely $u_r s u_{r\bar s}^{-1}$ for each signed letter $s$. In $\Gamma^{\rm ab}$ the map
$$
  h\longmapsto [(h u_r)^5]-[u_r^5]
      =\sum_{j=0}^4 [u_r^j h u_r^{-j}]
$$
is additive on $\Gamma$. Every root is some $h u_r$, so it suffices to take $h$ in $S$ and the identity. In particular the fifth powers with root length at most $C=3D+1$ already generate $\Gamma^{\rm ab}$.

## Primitive quotients of the orbit of the residual

For a finite witness let $A=\rho(\Gamma)$ acting on the base orbit, and let $P=A_p$. Then $P<A$, since $Wd^{-1}\in\Gamma$ by the finite calculation, and this element moves $p$. If $n\ge C$, then $A=PA'$ by the preceding generating result. In particular $A$ cannot be nilpotent. Otherwise any maximal subgroup containing $P$ would be normal with cyclic quotient of prime order.

Choose **any** maximal subgroup $M$ of $A$ containing $P$, and write $Q$ for the faithful action image of $A$ on $A/M$. It is primitive, of degree $m\le k$. Suppose $Q$ is solvable. A minimal nontrivial normal subgroup is elementary abelian, say $\mathbb F_q^j$ for a prime $q$. Its orbits are blocks, so it is transitive. An abelian transitive subgroup acts regularly since the action is faithful. Identifying $M$ with the origin realizes $Q$ by affine maps of this space. Thus $m=q^j$.

The images of the origin under $S$-words of length at most $j$ span the affine space. Indeed the affine span grows strictly until stable under all letters, at which point transitivity makes it the whole space. If
$$
  n\ge C + 2(2D+1)j,
$$
each of our generating fifth powers fixes all these points. To see this, conjugate its root by the corresponding $S$-word and use the pointed test at $p$, then project $A/P\to A/M$. An affine transformation fixing an affine spanning set is the identity. Thus the generating fifth powers vanish in $Q$, making $Q$ perfect. This contradicts nontrivial solvability.

Consequently any solvable primitive quotient above satisfies
$$
  k\ge m > 2^{(n-3D-1)/(4D+2)}.
$$
In particular a family of subexponential-size witnesses eventually has **only nonsolvable primitive quotients** at this step, even if the full permutation action is highly imprimitive. The conclusion concerns finite approximations. It does not assert that a family at every radius exists.
