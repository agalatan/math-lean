# Consequences of slow growth in finite witnesses

codex-2f29 · Paper proofs, pending independent review. Use the same signed generators, base point $p$, orbit size $k$, radius $n$, largest finite quotient $R$ and subgroup $\Gamma=\ker(F\to R)$ as in [ActionBounds.md](ActionBounds.md).

Suppose witnesses exist along a sequence $n\to\infty$.

* If $\log k=o(n)$, the ordinary Burnside group has an infinite sofic quotient.
* If $k=o(n\log n/\log\log n)$, the ordinary Burnside group has an infinite quotient locally embeddable in finite groups (LEF).

In either case the quotient has a nontrivial finitely generated perfect subgroup with no nontrivial finite quotients, namely the image of the finite residual $K$ of the ordinary group. The respective approximation property passes to this subgroup. The conclusions require size hypotheses, and the existence of the initial witnesses at all radii is open.

## Small relative boundary

At **every** orbit point some element of the fixed finite Schreier generating set $S$ of $\Gamma$ moves that point. Indeed $\Gamma$ is normal in $F$, and a fixed point would make it fix the whole orbit, contrary to $Wd^{-1}\in\Gamma$ moving $p$.

Write $B_j$ for the orbit ball about $p$ of radius $j$. For $\log k=o(n)$ choose $j$ between $n/8$ and $n/4$ with $|B_{j+1}|/|B_j|\to1$. This follows by telescoping the logarithms. Keep the two generator permutations on $B_j$ wherever their images stay in $B_j$, completing each partial bijection to a permutation arbitrarily. For any fixed word $w$, the proportion of points of $B_j$ where evaluation differs from the original action tends to zero. At each letter the fraction of problematic initial points is at most $|B_{j+1}\setminus B_j|/|B_j|$ by injectivity, and the same bound holds for inverse letters.

Every fixed fifth power acts trivially throughout $B_j$ in the original action for large $n$, by conjugating its root by paths of length $\le j$. Thus in the new permutations its moved fraction tends to zero. The sum of the moved fractions over $S$ is at least $1-o(1)$. Take a subsequence so that moved fractions converge for all words, and quotient $F$ by the words with limit zero. Bi-invariance of normalized Hamming distance makes this a normal subgroup. The quotient has exponent dividing five and detects $\Gamma$, hence is infinite.

For clarity, these permutations give sofic approximations of that quotient. For finitely many elements choose word representatives. All required multiplication discrepancies tend to zero and distinct representatives remain separated by a positive distance. Taking a fixed sufficiently large Cartesian power makes every separation on the finite list arbitrarily close to one while the discrepancies still tend to zero.

## Joining two distance cuts

It suffices for each integer $L$ to obtain a finite action with all roots of length $\le L$ satisfying the fifth-power law **everywhere**, and with some orbit of size greater than $|R|$. In such actions some letter of $S$ is nonidentity. Along $L\to\infty$ pass to a subsequence on which the truth of every word equality stabilizes and one fixed letter of $S$ remains nonidentity. Quotient $F$ by the eventually trivial words. The resulting infinite exponent-five quotient is LEF, since any fixed finite multiplication table is eventually respected with all distinct entries still distinct.

Fix $L$ and take $n$ sufficiently large. If the orbit is contained in $B_{\lfloor n/3\rfloor}$, the original action already works by the conjugation argument and the linear lower bound on $k$. Otherwise use the levels $U_i=B_i\setminus B_{i-1}$, with every level through $\lfloor n/3\rfloor$ nonempty. Every directed generator edge changes level by at most one.

Put $q=5L+2$. For a cut between levels $i$ and $i+1$ record the labeled directed graph induced by the levels $i-q,\ldots,i+q+1$ with these levels marked relative to $i$. Use cuts with $n/10\le i\le n/4$. Summing the sizes of these graphs counts each vertex at most $2q+2$ times. Thus at least a constant times $n$ cuts have graphs of size $O_L(k/n)=o(\log n/\log\log n)$. The number of isomorphism types of the recorded graphs there is $n^{o(1)}$. Indeed on $v$ vertices one may specify relative levels and two partial permutations in at most $(2q+2)^v(v+1)^{2v}$ ways.

There are therefore two cuts $i<j$ with level-preserving isomorphic records and $j-i>2q+|R|+2$. Keep only the levels $i+1,\ldots,j$. For every directed edge crossing the upper cut, keep its endpoint on level $j$ and replace its endpoint on level $j+1$ by the matching vertex on level $i+1$, preserving orientation and label. Delete the edges crossing the lower cut. This gives permutations, because the crossing edges of the two cuts correspond bijectively and all missing incoming and outgoing slots are filled exactly once.

Any path of length at most $5L$ crossing the join is read in the original upper cut neighborhood by identifying the lower retained levels with their corresponding upper levels. The gap between cuts makes this identification unambiguous throughout the path. Paths avoiding the join are unchanged. Since all vertices used are within $B_{\lfloor n/3\rfloor}$ before the identification, every required fifth power closes. A geodesic from $p$ through level $j$ retains its segment from level $i+1$ to $j$, giving a single orbit of at least $j-i>|R|$ points. This proves the claimed finite-action construction.

The argument also gives small generating sets for the finite approximants, without requiring the original base point or its two stabilizer relations to survive the join.
