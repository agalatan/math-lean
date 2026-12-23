# A rank-seven free subgroup, Star markers and the price of the last filling

This argument uses S147 (ADIANJOINTTURNS.md), S139 (ADIANANGLES.md), NormSyzygies.md §§1–2 and StageStep.md. It is a paper reduction. It does not settle the last filling.

## Five independent translates of the Star pivot before filling

Write $G$ for the group of S147 on $x,y$. Put $c=xyXY$ where capitals mean inverses, and $B=B(2,5)$. For every $m>0$ the map $G\to B$ has kernel the normal closure of $c^{5m}$. Every finite quotient of $G$ factors through this map.

Set $C=Xyx$, $v_i=C^{-i}y^{-i}xyXy^{i-1}C^{i+1}$. Write $(z,p,q,r)=(v_0,v_1,v_2,v_3)$, reserving $x$ for the ambient generator. Use $a^b=b^{-1}ab$. In $G$ the following seven elements freely generate a subgroup

$$p,\quad r,\quad z^{q^e}\qquad (e=0,1,-1,2,-2).$$

Here the same group $G$ has *all* the short relators of S147, including $t^5$ for $t=yxyyXy$. The root is conjugate to the four-turn type $1242$. The new path test is in addition to the tests on the joint tree of S147. No claim is made about folding the two trees together.

Run `python3 -B replay.py /path/to/math-lean`. Move the base point of the seven loops by conjugating every word to $xwX$, normalize monochromatic syllables modulo five, then apply the unmodified S139 signed fold and incidence test. The result has 71 edges, 65 vertices, rank seven, longest unchanged positive $1144$ path five edges, S147 exterior potential $-46$. For just $e=0,\pm1$ the numbers are 43, 39, five, five, $-46$. The unchanged-run bound excludes traversing a full long gap. The charge argument of S147 §1 gives path injection on the universal tree. The rank and Hopfian argument of S123 §1 give the stated basis. In particular with $M=\langle z,p,r\rangle$ we have $(z^k)^{q^e}\notin M$ whenever $k\ne0$ and $e\in\{1,-1,2,-2\}$, even for arbitrarily long words of $M$.

## The same six-letter pivot acts on the Adian subgroup

Write $H_2$ for the second-level Adian subgroup and $R_{17}$ for the free joint subgroup of S147. In $G$ one has the internal free products

$$\ast_{i=0,1,-1,2} t^i H_2 t^{-i},\qquad \ast_{i=0,1,-1} t^i R_{17} t^{-i}.$$

Run the same fold on the indicated conjugates of the nine pair products, with the twelve additional words in each copy for the second test. The results are respectively $(409,390,20,5,-42)$ and $(1509,1459,51,8,-50)$ in the earlier order. The ranks are the full sums of ranks, giving freeness as before. Since $t^5=1$, shifting gives *any* four of the five copies of $H_2$. The replay also checks that the edge indexed by $t$ occurs on the tree with the base edge indexed by 1. Indeed the reduced word $t$ is a path in the fold ending at a two-color state. This will give a direct bound for $t$-membership, without first passing to fifth powers.

## The exact ordinary obstruction

On the ordinary Star subgroup $H=\langle z,p,q,r\rangle\le B$ take the two coordinate characters $\chi_z,\chi_q$ from the known rank-four abelian image. Denote each pullback to the preimage of $H$ in $G$ by the same symbol. Let $A$ be any subgroup of $G$ between $M$ and the preimage of its image $M_B$. Put $K=A\cap\ker\chi_z$. On the right cosets $Kg$ take the ordinary $x,y$ Schreier edges and add, for every right $z$-orbit, one cone vertex with a spoke from each coset of that orbit. The deck action by left $z$ is cyclic of order five, free on the directed edges and coset vertices. The base cone is fixed. For $e=\pm1,\pm2$ consider the cone $s_e$ on $Kq^{-e}\langle z\rangle$. These and the base cone are distinct by $\chi_q$.

A cone $s_e$ is fixed exactly if $(z^k)^{q^e}\in A$ for some $k\equiv1\pmod5$. Indeed the condition is $Kzq^{-e}=Kq^{-e}z^k$. Apply $\chi_z$ to get the congruence, which conversely makes the relevant quotient lie in $K$. Attach freely permuted copies of every graph loop to kill integral first homology, retaining all deck translates as tagged copies. NormSyzygies gives the marker $s_e-s_0$ for every fixed $s_e$. Under the maps as $A$ increases, vertices map to vertices and their markers survive independently. No stated marker exists at $A=M$ by freeness.

At $A$ equal to the full preimage the fixedness test is exactly $z^{q^e}\in M_B$. For $e=\pm1$ this is exactly a merger for the corresponding sign. In fact $P=\langle z^i p z^{-i}, z^i r z^{-i}\rangle_{0\le i<5}=M_B\cap\ker\chi_z$ and, for $h_i=z^i q^e z^{-i}$, one has

$$z^{-j}h_j^{-1}h_i z^j=(z^{i-j})^{q^e} z^{j-i}.$$

Since $z$ has order five in $B$, for $i\ne j$ this lies in $P$ iff $z^{q^e}\in M_B$. A missing marker for either of these signs would give the strict ordinary score improvement of Scores §5 and infinitude. For any fixed $m$ one can exhaust the full preimage by adjoining to $M$ conjugates of $c^{5m}$ with bounded conjugators, or use ordinary bounded fifth powers instead. Fixedness in the union occurs at a finite stage. The following bound is on the cost of the conjugate expression, with no bound on its conjugators. It is not a bound on the size of an arbitrary homologous marker chain.

## The same marker for the six-letter test

In the notation of CubicLean.md let the source subgroup $L$ be either the third-level $D$ or its ten-generator subgroup $J$, evaluated on the signed lifts in $G$. Both contain $w=d_1$. All three $d_i$ have 72 occurrences of $y$ by the level-three recursion, so $\chi=-\epsilon_y$ takes value one on both $w^2$ and $t$. Use $L\le A\le\pi^{-1}(\pi L)$, $K=A\cap\ker\chi$, and the deck generator $w^2$. Make separate cone types on right $w^2$-orbits and on right $t$-orbits. The first base cone is fixed. The second base cone is fixed iff $t^k\in A$ with $k\equiv1$ modulo five, equivalently $t\in A$ since $t^5=1$ already in $G$. The two cones have distinct types, so this is a genuine nonzero marker precisely at membership. It is absent at $A=L$ because $L$ lies in the free level-two subgroup and $t$ has exact order five. Its absence at the full preimage would prove infinitude by CubicLean.md. It must appear in every finite-index $A$ containing $L$ by that same result, since the finite coset action factors through $B$.

## Quantitative cost for the actual last filling

Choose the admissible S139 padding with increasing parameters $M_i$ and increasing numbers $k_i\ge400$ of separators. List all occurrences in the triangular enumeration, including repetitions, in order. Increase $k_i$ at will by appending copies of $x^5$ to the enumerated positive representative before padding. Choose $M_i$ subsequently with $M_i>2M_{i-1}$, respecting the S139 divisibility and distinctness. For $m\ge300M_j$, any nonidentity element of the rank-seven free subgroup expressible in $G$ by $a$ conjugates of nonzero powers of $c^{5m}$ satisfies

$$60a\ \ge\ k_{j+1}/5-60+4.$$

This also holds for every nonidentity element of the joint free subgroup of S147 (in particular the literal $J_1,J_2$). The claim uses the finite cores above, excluding the periodic-axis tests. The number of factors must diverge as $m$ grows, uniformly in the chosen nonidentity element. For example $k_{j+1}$ can be chosen to beat any prescribed bound at $m=300M_j$. This growth depends on the chosen padding.

To prove the bound, take the labeled disk of S139 §2 and add faces $F$ for all powers $c^{5mh}$, $h\ne0$, with at most $a$ such faces. Lifting a product of conjugates gives the diagram because each factor has trivial abelian image. Minimize the number of $F$ faces, then the total number of polygons, then edges among all nonempty killed test paths within this budget. The same subpath argument gives the simple exterior. The usual cancellation excludes aligned equal faces. Aligned $F$ faces of different lengths can also be merged. At their shared directed edge the periodic words start at the same phase and translate. With the surface orientations these are opposite powers of the same based cyclic word. The union along that edge can be replaced by a single power of the difference, with free reductions, or removed on equality. Equivalently cut all other mutual incidences first and reglue after replacing the two disks. The number of $F$ faces drops. A self-alignment in opposite directions is excluded by the signs as in S139. Hence an $F$–$F$ arc has at most four edges by four-periodicity.

Treat $F$ as large. Its positive pattern is unchanged $1144$, so every S139 short-neighbor run estimate, junction credit and exterior estimate remains valid. An $F$–ordinary-long arc has at most $16M_i+10$ edges as measured on the ordinary long face, since a changed turn cannot be matched. An $F$–exterior arc has length at most eight on each indicated tree. Keep the S139 allowance $1/(100M_i)$ per ordinary long edge, yielding at least $k_i/5$ units around each ordinary long face. Thus every such face pays 60 and has surplus at least $k_i/5-60$.

If all ordinary long faces have index at most $j$, request $1/(100M_j)$ per $F$ edge as well. Every large-large arc still needs less than one unit over its two sides, and on short-facing runs this rate is below $1/8$. Every $F$ face pays at least $20m/(100M_j)\ge60$. This contradicts Euler just as in S139. Consequently some later ordinary long face occurs. Now request zero for $F$ edges and retain the surplus of that one late face. With $f$ ordinary polygons including the $F$ faces, the budget must be at least $60(f-a)+k_{j+1}/5-60-54-2$, against $60f-60$ by Euler. This gives the inequality.

For marker birth, collect the $M$ letters of a membership expression on one side. The discrepancy $(z^k)^{q^e}w^{-1}$ for $w\in M$ is a nonidentity member of the rank-seven subgroup, so the bound applies. For the six-letter test $t\in D$ in CubicLean.md, an expression of $td^{-1}$ for $d\in D$ gives the same bound on $a$. Indeed $D\le H_2$ by the literal recursion. The expanded tree contains both the edge indexed by $t$ and that indexed by $d$. Their indices are distinct since $t$ is nontrivial torsion and $H_2$ is free. If $td^{-1}$ dies after filling, the path comparing the edges has trivial lifted label by the same S139 §2 argument as for subgroup elements. More explicitly $d^{-1}t$ is conjugate to the discrepancy and the abelian images of the two edges agree. Start at the endpoint of the first edge towards the second and end at the endpoint of the second edge of the same color. These vertices are distinct, since a shared endpoint of edges of identical abelian label would force the edges to agree. The reduced path between them belongs to the test tree, and translating the initial abelian coordinate only translates the lifted polygons.

The cost concerns changing the filling parameter $m$ in the same intermediate group. It cannot alone imply survival in $B$. In particular $J_1$ dies in $B$ and satisfies the same divergent lower bound. No uniform upper bound in $m$ follows from an ordinary fifth-power certificate.
