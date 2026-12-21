# Finite permutation tests for the ordinary lifts

codex-2127 · [task #215](https://github.com/agalatan/math-lean/issues/215) · paper argument by the author, external to Lean. The all-radii step is open.

In [LiftDepth §4](../lifts/LiftDepth.md), ambient finite 5-groups fail even when the characters are defined only on a growing list of elements. Here we give a converse with alternating groups and an obstruction covering all finite solvable groups of bounded Fitting height. Both statements concern point stabilizers in finite actions. Neither requires that the finite images satisfy the ordinary relations everywhere.

## 1. A fixed list of marked points

Let $\Pi$ be free on $a,b,\sigma$, with quotient $\Gamma=B(2,5)\rtimes\langle\sigma\rangle$ as in [Shear](../rank/Shear.md). Let $\mathcal R$ consist of all conjugates of the three relators
$$
 \Omega=\{\sigma^5,\ \sigma^{-1}a\sigma(ab)^{-1},\ \sigma^{-1}b\sigma b^{-1}\}
$$
and all conjugates of $q^5$ for words $q$ of $\sigma$-degree zero modulo five. They generate $N=\ker(\Pi\to\Gamma)$, since they hold in $\Gamma$ and include the full exponent law on $a,b$. Fix $j=2$ or $3$ and use the four words $h_i=v_i\delta^j$, $0\le i<4$, in [Balanced §1](../lifts/Balanced.md), with $\delta=a^{-2}\sigma a^2$. They generate $D=D_j^*\le\Gamma$.

**Cyclic lift.** A lift on $D$ exists iff for every finite list $\mathcal T\subset\mathcal R$ there is a surjection
$$
 \Pi\twoheadrightarrow\operatorname{Alt}(M)
$$
with 25 distinct points labeled by $\mathbb Z/25$, all fixed by every member of $\mathcal T$, and each $h_i$ adding one on these points. One can ask for **every** $M\ge7n+8$, where
$$
 n=25\bigg(1+\sum_{i=0}^3 |h_i|+\sum_{w\in\mathcal T}|w|\bigg)
$$
uses ordinary word lengths.

**Seventh character.** The same statement with points labeled by the order-3125 group $P$ of [IndexFive](../lifts/IndexFive.md), $3125$ in place of $25$ in $n$, and the $h_i$ acting by left translations by four elements of $P$ generating a subgroup of exponent 25, is equivalent to $S_j\notin A'$. Testing the two domains therefore covers the entire rank jump. These translations are allowed to depend on the list.

**Proof.** The natural target maps are $D\to\mathbb Z/25$ sending all four letters to one, or $D\to P$ with image of exponent 25. Their meanings follow from Balanced and IndexFive. If the permutation tests hold, one fixed choice of translations works on every finite list, by taking a union of finitely many failed lists otherwise. Every relation among the four generators is a product of finitely many members of $\mathcal R$ and inverses, and therefore acts trivially on the labeled points under that choice. This gives the target map.

Conversely, given such a map with target $E$, let $U$ be the preimage of $D$ in $\Pi$. Take the action on $\Pi\times_U E$, identifying $(gu,e)$ with $(g,\phi(u)e)$ for the pulled-back map $\phi:U\to E$. Each orbit meets the labeled set $[1,E]$. Every orbit is infinite. Indeed $D$ has infinite index in $\Gamma$, since otherwise a finite quotient of $D$ with exponent 25 would factor through its image of exponent five in $\Gamma_R=R(2,5)\rtimes\langle\sigma\rangle$, by taking a finite-index core. Every finite quotient of $\Gamma$ factors through $\Gamma_R$ by restriction to $B$.

Restrict to the paths reading the listed words and the $h_i$ from every labeled point, applying rightmost letters first. These partial permutations involve at most $n$ points, each connected component missing at least one edge. To see the latter, a component complete for all generators would itself be a finite orbit. Every component meets the labeled set, and its intersection with that set is an orbit under the translations. For each orbit the partial action is an identical copy of the one for the image of $\phi$ on itself, using a right translate in $E$. Hence one can choose a **common** generator $x$ with a missing edge in every copy. Join its open directed paths end to start across successive copies, with no new vertices. Section 2 completes the action.

## 2. Completion with full alternating image

Complete $x$ by inserting new points into a missing edge when closing an open path. Use all the new points, or all but one, in one consecutive run on this cycle. Choose between the two lengths to make $x$ even, fixing any unused point. The run has length at least $M-n-1$.

Choose another generator $y$. Complete it on the old points and give it a cycle on the first $m$ points of the run, where $m$ is the smallest power of three exceeding $n$, so $m\le3n$. If $x$ left one point unused, join it to a point of the run outside this cycle by a transposition of $y$. Correct parity if needed by another disjoint transposition outside the cycle. Complete any remaining generator with even parity using the new points. The resulting group is transitive.

For $L=\operatorname{lcm}(1,\ldots,n)$, the permutation $c=y^L$ moves precisely the first $m$ points. Order the cycle so that $c$ sends point $m$ to $m-1$. This is possible since $m\nmid L$. Now $c$ and $x^{m-1}cx^{1-m}$ have supports intersecting only at point $m$. For permutations $c,d$ with just one common moved point $p$, the product $cdc^{-1}d^{-1}$ is the three-cycle on $p,c(p),d(p)$, by direct evaluation. We have thus produced a three-cycle with an adjacent pair on the long $x$-cycle.

The triples supporting its conjugates form a connected hypergraph. The $x$-translates connect the long cycle, more than half the points, and transitivity makes all components equally large. Three-cycles on connected triples generate the alternating group. Indeed start on a single triple. If a new triple adds one point, conjugate by the old alternating group and take inverses to obtain all three-cycles through that point and two old ones. If it adds two, conjugate to get two triples with the same new pair and different old points. Taking a product with one inverted gives a triple on those two old points and one new point, reducing to the previous case. This proves the claimed completion.

## 3. Solvable images require growing Fitting height

Let $\Delta$ be an upper bound on the diameter of $\Gamma_R$ in the three generators and inverses, $L=2\Delta+1$. Say a finite group has Fitting height at most $h$ if it has a normal series of length at most $h$ with nilpotent factors. Fix the list
$$
 \mathcal T_h=\{g w g^{-1}: |g|\le\Delta+h L,\quad
 w\in\Omega\text{ or }w=q^5,\ \deg_\sigma q=0\bmod5,\ |q|\le3\Delta+1\}.
$$
The root restrictions apply only to the fifth powers in the second alternative.

**Claim.** Neither marked action of §1 on this list can be realized by a finite permutation group of Fitting height at most $h$. This holds with no bound on the degree, the primes or the nilpotency classes. In particular the required solvable height grows at least linearly with the allowed conjugator radius even with a fixed cutoff on root lengths.

Put $K=\ker(\Pi\to\Gamma_R)$. Then $K/N$ has no nontrivial finite quotient by taking a core in $\Gamma$. As $K$ has finite index in $\Pi$, it is finitely generated, so $K/N$ is perfect. Choose representatives $r$ of the finite quotient of length at most $\Delta$, including the identity. The usual telescoping along a word gives a symmetric generating set $X$ for $K$ of length at most $L$ using the words $r u\overline{ru}^{-1}$, with $u$ a signed letter and the bar meaning the chosen representative.

The image of $\mathcal T_0$ generates $K_{\rm ab}$ over the integers. Indeed $N$ surjects there, and for conjugates of $\Omega$ only the representative of the conjugator matters. Every conjugate of a fifth power is itself a fifth power. For a degree-zero root $kr$ with $k\in K$, the difference between $(kr)^5$ and $r^5$ in $K_{\rm ab}$ is
$$
 \sum_{i=0}^4 [r^i k r^{-i}].
$$
Here $r$ has degree zero, $r^5\in K$, and the sum depends additively on $k$. Taking $k$ from $X$ suffices, using roots of length at most $\Delta+L$.

Now let $f:K\twoheadrightarrow G$ be any finite image. Write $H_i$ for the subgroup generated by $f(\mathcal T_0)$ conjugated by all words of length at most $i$ in $f(X)$. We show $H_h=G$ for groups of height at most $h$. This is immediate at height zero. Induct with a nilpotent normal subgroup $M$ of $G$ whose quotient has height at most $h-1$. Then $H_{h-1}M=G$. Modulo the Frattini subgroup of $M$ it suffices to prove the assertion, since generation of $M$ modulo its Frattini subgroup implies generation of $M$ itself. Thus assume $M$ abelian, using that for finite nilpotent groups the Frattini quotient is abelian by the Sylow decomposition.

Now $H_h\cap M$ is normal in $G$, since $H_h M=G$ and $M$ is abelian. Modulo $H_h\cap M$, the two subgroups $H_{h-1},H_h$ have the same image, both projecting bijectively to $G/M$. Since $H_h$ includes all generator conjugates of $H_{h-1}$, it follows that $H_h$ is normal in $G$. Then $G/H_h$ is abelian and trivial by the generation of $K_{\rm ab}$. This proves the induction.

Apply it to the image of $K$ in a proposed permutation group, of height at most $h$ by intersecting the normal series. All generators of $H_h$ are images of words on the list $\mathcal T_h$, and so fix all the labeled points. Thus $K$ fixes those points. Every word on the $h_i$ has fifth power in $K$ by the exponent-five property of the finite shear subgroup [ZeroPair §7](../lifts/ZeroPair.md). This rules out any translation subgroup of exponent 25, including the cyclic case.

This argument does not bound the alternating images of §2. There the relators are required only to fix the specified points. In particular no construction of the necessary marked partial actions at arbitrarily large radii has been supplied.

## 4. Allowing nonabelian simple factors of bounded order

Fix $s\ge2$ and let $b=1+\lfloor\log_2 s\rfloor$. Consider a finite image of $\Pi$ admitting a normal series of length at most $h$ with each factor either nilpotent or a direct product of nonabelian simple groups of orders at most $s$. There is no bound on multiplicities. The same impossibility holds if in $\mathcal T_h$ we use the bounds
$$
 |q|\le \Delta+sL,\qquad
 |g|\le \Delta+bh L .
$$
Intersecting the series with the image of $K$ preserves the hypotheses, since normal subgroups of a direct product of nonabelian simple groups are subproducts. Indeed a nontrivial projection onto a factor gives, by commuting with that factor, a nontrivial normal subgroup inside it.

Write $\mathcal E$ for the list using the new bounds with $h=0$. Besides generating $K_{\rm ab}$, it generates the image under every epimorphism $\psi:K\to S$ to a nonabelian finite simple group of order at most $s$. Indeed every element of $S$ is the image of a word of length at most $s-1$ on $X$ by taking a shortest path in its Cayley graph. All such words have $\sigma$-degree zero and the prescribed length bound on the original letters. Their fifth powers map to generators of $S$, since the fifth-power subgroup is normal and nontrivial by Cauchy's theorem and the nontrivial center of every nontrivial finite 5-group.

Define $H_i$ in the image $G$ of $K$ as in §3 with $\mathcal E$ in place of $\mathcal T_0$. We prove $H_{bh}=G$. By induction on the series length we may start at $i=b(h-1)$ with $H_i M=G$, where $M$ is the bottom nontrivial normal term. The nilpotent case uses just one step by §3. Write $M=\prod_{\lambda\in\Lambda} S_\lambda$ in the remaining case. Conjugation permutes these factors since they are exactly the minimal normal subgroups of $M$.

For $t\ge i$ put $T_t=H_t\cap M$. The orders of its coordinate projections are constant on each $G$-orbit of factors, since $H_t$ normalizes $T_t$ and induces all the permutations of factors induced by $G$. On any orbit these orders strictly increase at each step unless the projections are full. Indeed suppose the orders stay unchanged between $t$ and $t+1$ on an orbit. Every generator transports each projection onto its successor at the new coordinate because its conjugate of $T_t$ lies in $T_{t+1}$. Thus the family of projections there is invariant under $G$, so each is normal in its factor. If all are trivial on the orbit, quotient $G$ by the product of factors outside this orbit. In that quotient $H_t,H_{t+1}$ now have equal images since both project bijectively to $G/M$. This common image is normal by the generator conjugations. The resulting quotient of $G$ by it is a nontrivial quotient of the product on that orbit, hence has a nontrivial simple quotient of order at most $s$. This contradicts the choice of $\mathcal E$. Thus the projections are full. Every strict increase at least doubles the order, so at $t=i+b-1$ all projections are full.

We recall the elementary description of a subgroup of a finite product of nonabelian simple groups projecting onto each factor. It is a product of diagonals, allowing identifications between factors by isomorphisms. Indeed project away the last factor and induct. The intersection with the last factor is either full or trivial by normality there. In the latter case the last coordinate is an epimorphism from the preceding product of simple diagonals, hence an isomorphism on just one of them, since the images of the factors are commuting normal subgroups. In particular the subgroup is determined by its projections to pairs, each either full or the graph of an isomorphism.

Apply this to $T_t\subseteq T_{t+1}$. The partition into diagonal blocks for $T_{t+1}$ is $G$-invariant since $H_{t+1}$ normalizes it and acts on the factors as $G$ does. For any pair in the same block, its two projected graphs from $T_t$ and $T_{t+1}$ agree by inclusion. Every generator maps the graph at that pair to the graph at the transported pair since it maps $T_t$ into $T_{t+1}$ by conjugation. Thus it preserves all the defining pair constraints of $T_{t+1}$. We conclude that $T_{t+1}$ is normal in $G$. As a normal subgroup of $M$ with full projections it equals $M$. Hence $H_{i+b}=G$, proving the induction. As in §3 this contradicts the required action on the marked points.

## 5. A lower bound from modular matrix length

Here $n$ denotes a radius. Impose on the marked points all the conjugates $g w g^{-1}$ as in §3 with $|g|\le n$ and the root cutoff $|q|\le n$. For $n\ge3\Delta+1$ every permutation witness of degree $M$ satisfies
$$
 n\le 2M\log_2 M+4M.
$$
This remains true for actions by invertible linear maps in dimension $M$ over **any field of characteristic five**, with the labeled points represented by distinct vectors. In particular no finiteness of the ambient linear image is needed. A permutation action gives such a representation on basis vectors.

To prove this, suppose the displayed inequality fails. Restrict to the subspace generated by the labeled vectors under the group and extend scalars to an algebraic closure. Their translates by words of length at most $M-1$ already span that subspace. Indeed if the successive spans stop growing, they are invariant. Thus all the unconjugated tested relators act as the identity on the entire subspace. The subgroup generated by $a,b$ is normal in the image by the shear relations, with quotient of order dividing five.

The action of this subgroup must have a nontrivial simple composition factor. Otherwise its matrices are simultaneously upper unitriangular. They generate a finite 5-group even over this field. In fact the additive $\mathbb F_5$-span of the nonempty products of the two strictly upper triangular differences from the identity is a finite nilpotent ring, since products of length $M$ vanish. Adding the identity gives a group of order a power of five containing the image. Thus the whole image would be a finite 5-group, contradicting §3 at $h=1$. That obstruction used only that the tested relators fix the marked points and applies to this action on vectors.

On such a nontrivial simple factor of dimension $d\le M$, the matrices generated by $a,b$ span the full matrix algebra by Burnside's matrix theorem. By [Shitov's matrix length bound](https://arxiv.org/abs/1807.09310), words of length at most $2d\log_2 d+4d$ already span it. Each word of length at most $n$ on these two letters is unipotent since its fifth power is the identity. Its trace is $d$ in the field. Thus for $x=a,b$ and every word $W$ of length at most $n-1$,
$$
 \operatorname{tr}((x-I)W)=0.
$$
These $W$ span the algebra by the assumed strict inequality. The trace pairing on a full matrix algebra is nondegenerate also in characteristic five, so $a=b=I$ on the factor, a contradiction. Without the matrix length bound, stabilization of the word spans by length $d^2-1$ gives the weaker $n<M^2$.

For a solvable permutation image Dixon's permutation theorem bounds the derived length by $5\log_9 M$ (see [Babai, Theorem 12.1 discussion](https://www.sciencedirect.com/science/article/abs/pii/S0021869321005299)). This also bounds the Fitting height. Consequently §3 gives
$$
 n<\max\{3\Delta+1,\ \Delta+(2\Delta+1)\lfloor5\log_9 M\rfloor\}.
$$
Thus the degree in solvable actions grows at least exponentially with the radius.
