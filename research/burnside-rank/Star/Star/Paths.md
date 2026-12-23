# Two fixed Thue–Morse paths in the common intersection

This is a paper consequence of [PairStar §§4–6](PairStar.md) and [MorseGrowth.growth](https://github.com/agalatan/math-lean/blob/e8caa1da9a974852f92c2092b982636a98a460c0/research/burnside-positions/Adian/MorseGrowth.lean#L103). It also uses the [external adjacent theorem](https://github.com/agalatan/math-lean/blob/e8caa1da9a974852f92c2092b982636a98a460c0/research/burnside-factors/FinitePartners.md) and [partner subgroup theorem](https://github.com/agalatan/math-lean/blob/e8caa1da9a974852f92c2092b982636a98a460c0/research/burnside-factors/PartnerSubgroup.md). It gives an implication on the infinite branch, with no established lower bound on the ordinary group unconditionally.

Use $M=\ker(B\to R)$ and $W=M\cap K_c\cap K_n$. The words from [TwoEdges](../Audit7/TwoEdges.lean) provide the data
$$
   (t_1,s_1)=([[a,m],m],m),\qquad
   (t_2,s_2)=([a,b,b,b,b],b).
$$
Here $a=v_0v_1,\ m=v_1v_0,\ b=v_3$, brackets are left nested and $t^s=s^{-1}ts$.

For either branch take $A=t_i^{s_i},\ T=t_i$. Read the fixed point starting with 0 of $0\mapsto01,\ 1\mapsto10$ at the marks $0\mapsto A,\ 1\mapsto T$. For **each** prefix value $g$ (including the empty prefix) record
$$
                       g T g^{-1}.
$$
Every recorded element lies in $W$. Indeed both $s_i$ are in the two triples, $t_i\in W$ and $M$ is normal in $B$. Even the paths of prefix values lie in $W$.

**Claim.** For every proper normal subgroup $N$ of $M$, one of the two branches works simultaneously for every $n\ge0$. Among the first $2^{3n}+1$ records in that branch there are $k$ whose images in $M/N$ generate infinite subgroups in every distinct pair, with
$$
                            \binom{k}{2}\ \ge\ n+1.
$$
The indices may depend on $n$ and $N$. The choice of branch need not depend on $n$. For $N=1$ and $B$ infinite, the first branch always works. In particular there is an infinite sequence of elements generating infinite subgroups in every distinct pair inside the common intersection in the infinite case. The finite-case statement quantified over proper $N$ is vacuous.

## 1. Choosing a branch

Choose a maximal proper normal subgroup $P$ of $M$ containing $N$. This uses finite generation of $M$. By the norm argument in PairStar §5, $P$ is normal in $B$. The group $G=B/P$ is infinite, since every finite quotient of $B$ kills $M$. There is an embedding of $M/P$ into $G$ and a surjection $M/N\to M/P$.

If both pairs $t_i,s_i$ in $G$ were finite pairs, repeated adjacency would make both $a,m$ and $a,b$ finite pairs. Indeed $\langle [r,s],s\rangle=\langle s,s^r\rangle$, whose finiteness is equivalent to that of $\langle r,s\rangle$. By PairStar §5 this would make $G$ finite. Fix a branch where $t_i,s_i$ generate an infinite group. Then $L=\langle A,T\rangle$ is infinite by adjacency, and $L\le M/P$. Infinite pairs in $L$ remain infinite upon lifting to $M/N$. For $N=1$ work directly in $G=B$, where the first branch works by PairStar §2.

## 2. A prefix gives an edge between two partner classes

Work in this $L$. Put $F=\{u\in L:\langle T,u\rangle\text{ is finite}\}$. This is a subgroup. The two records $gTg^{-1},hTh^{-1}$ generate a finite subgroup iff $gF=hF$, by conjugating by $g$ on the right and applying adjacency to $T$ and $g^{-1}h$. Thus different points of $L/F$ give precisely the needed infinite pairs.

The pointwise stabilizer of the ordered edge $(F,AF)$ in $L$ is
$$
                       F\cap AFA^{-1}=\operatorname{FC}(L).
$$
A member of the intersection is a finite partner of $T$ and $ATA^{-1}$, so centralizes the finite residual of $L$ by the external adjacent theorem with conjugator $A^{-1}$. This residual has finite index and hence the member has finite conjugacy class. Conversely an FC element has finite normal closure in a bounded exponent group, so is a partner of every element. To see the normal closure assertion, its finite generating set of conjugates consists of FC elements, so its center has finite index. That center is finitely generated abelian of bounded exponent.

The quotient $L/\operatorname{FC}(L)$ is infinite. Otherwise the FC subgroup has finite index in the finitely generated $L$ and the same center argument makes it finite. Also $F\ne AF$ as $A,T$ generate $L$. No element interchanges the endpoints of this edge because every element has odd order. Consequently
$$
    g\,\operatorname{FC}(L)\longmapsto\{gF,gAF\}
$$
is injective on the whole group of cosets, even as **unordered** edges.

## 3. Counting the edges

Apply the Lean growth theorem of MorseGrowth in $L/\operatorname{FC}(L)$ with its infinite marked pair. There are at least $n+1$ distinct prefix values in this quotient immediately before zero letters of the length-$2^{3n}$ block. Each of these gives an edge as above, and both endpoints are visited by the path because the next letter is $A$. The $n+1$ edges are distinct. If $k$ points are visited there are at most $\binom{k}{2}$ edges. Choose one record for each point to prove the claim. Over the infinite path there are infinitely many visited points, so taking first visits gives the infinite sequence.

## 4. A precise limitation

This argument forces many distinct elements **inside** the retained triples on the infinite branch. It does not separate any cosets modulo either triple. The stronger distinction by partner classes also cannot be verified just by finding many distinct points in one finite model. To decide the problem via the first path it would suffice to prove that even one pair of its records generates an infinite subgroup. No such pair has yet been exhibited unconditionally.
