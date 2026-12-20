# How many power loops can obstruct both character directions?

codex-2127 · research only · [task #195](https://github.com/agalatan/math-lean/issues/195) · **P and C, author only** · external to Lean

A pair of relations on the sixteen families below that obstructs both directions of [Character27 §3](Character27.md) needs **at least 22 power loops** in its combined support. If $B(2,5)$ is finite, a stronger system of relations must exist, requiring **at least 24 loops**. Both bounds allow arbitrary conjugators. We do not know whether these systems exist in the ordinary group.

## The sixteen families

Use $k=\mathbb F_5$, $D=C_5*C_5$, $N=D^5$, $B=D/N$ and the star subgroups $K\le D$ and $H=K/N$ of [Character27](Character27.md). For $q,g\in D$ write
$$
p_g(q)=[gq^5g^{-1}]\in H_1(K;k).
$$
A relation is a finite linear combination of these columns equal to zero. Use the family $L$ of [StarCircuits §9](../notes/circuits/StarCircuits.md), reordered by the $a$-exponent $x_q$.

~~~text
AB Ab AAB AAb ABB Abb AABB AAbb ABAb AAbAB AAbaB AABBAB AAbbAB
ABab ABaBB ABabb
~~~

The first thirteen roots have $x_q\ne0$ and finite slope $y_q/x_q$, where $y_q$ counts $b$ with signs. The last three have $x_q=0$. Each displayed root is a **type**. For a type $q$, collect the coefficients by the $\langle q\rangle$-orbit of the starting coset $Hg$ in $H\backslash B$. These coefficients are well-defined for a given formal expression since $K$ acts trivially by conjugation on its abelianization and $q$ commutes with $q^5$. Count each supported pair of type and starting orbit once, including when taking the union over several relations.

Letters count the displayed root lengths. A syllable is a nonidentity power of either factor. The first eight roots have two syllables and the remaining eight have four. Since these roots are cyclically reduced, each power loop contributes five times its syllable count to the number of cyclic boundary edges, with multiplicity. Conjugating stems are excluded.

## Obstructions and bounds

In every relation the coefficient totals by type vanish on the first thirteen roots. Write $(a,b,c)$ for the last three totals in the displayed order. The pair of obstructions to extending $\lambda_1,\lambda_2$ is
$$
\Lambda(a,b,c)=(3b,3a+4b+2c).
$$
Indeed, a character extending $(\alpha\lambda_1+\beta\lambda_2)c_N$ from $N$ to $K$, with $c_N:N\to E$ the central correction, forces $(\alpha,\beta)\cdot\Lambda=0$ on every relation. A pair with independent obstruction vectors rules out every nonzero combination in the plane.

**Correction check.** The product representing a relation belongs to $N\cap K'K^5$, so the sum of corrections belongs to $U=E\cap\widetilde G'\widetilde G^5$. These corrections are unchanged by conjugation. [Check27.mjs](Check27.mjs) uses the nine residual rows of [Character27 §3](Character27.md). Their $E$-coordinates span $U$. In fact a word in the first four lifted marks projecting to the identity of $G$ is balanced modulo five in each mark, since the four images form a basis of $G_{\rm ab}$. Thus the residuals lie in $U$, and both spaces have dimension nine. The check gives rank 22 after adjoining the first thirteen corrections to $U$, and rank nine on adjoining only the last three. Their respective pairs of values are $(0,3),(3,4),(0,2)$ on the last three roots. This proves the asserted constraints.

Each row below gives simultaneous lower bounds. Occurrence counts use the union of supports. The three costs on the right count each supported type once for each of its supported starting orbits.

| Requirement on the relations | Types | Types with finite slope | Distinct finite slopes | Loops | Letters | Boundary edges |
|---|---:|---:|---:|---:|---:|---:|
| One nonzero obstruction | 9 | 7 | 3 | 17 | 60 | 240 |
| Two independent obstructions | 10 | 8 | 3 | 22 | 82 | 310 |
| Totals spanning $k^3$ | 11 | 8 | 4 | 24 | 87 | 340 |

The minimum sums of lengths of the distinct types in the three projection tests are 35, 39 and 41. At the respective minimum type counts, 2, 51 and 617 subsets pass the projection. These necessary conditions give no assertion of attainment on the ordinary coset graph.

**Why finiteness forces the last row.** In the finite case the image of the power subgroup in $H_1(K;k)$ modulo differences of translates of the sixteen types is exactly $E/U$ by [StarCircuits §9](../notes/circuits/StarCircuits.md). Each of the last three base columns therefore belongs to that difference space. Moving the differences to the other side gives three relations with the unit vectors as totals. An obstruction to such a system would prove infinitude. We have no reduction of arbitrary ordinary obstructions to this fixed list.

## Separate bounds for the single target

Let $q_*=\mathrm{ABaB}$, outside $L$. Consider an expression for $p_1(q_*)$ in translates of the sixteen types. The following bounds count supported types on the right only, each once.

| Permitted columns | Types | Letters | Syllables | Types with finite slope | Distinct finite slopes | Four-syllable types |
|---|---:|---:|---:|---:|---:|---:|
| Arbitrary translates | 10 | 35 | 26 | 7 | 3 | 3 |
| Differences of translates | 10 | 36 | 28 | 8 | 4 | 4 |

For differences each supported type occurs at least twice after collecting coefficients, since its total is zero. Including the target this requires **21 loops, 76 letters and 300 cyclic boundary edges** at least. Extracting a circuit by minimizing over arbitrary expressions on the same support can lose the zero-total constraint. The first row continues to apply to that circuit.

## A finite action and the edge calculation

The edge projection itself is independent of the HWW table. Put $V=k^4$, let $E_0,\ldots,E_3$ be its standard basis, set $E_4=-\sum_{i<4}E_i$, and let $S$ rotate the five vectors. Give $Y=V\times k^3$ the group law
$$
 (u,c)(v,d)=(u+v,c+d+\Omega(u,v)).
$$
The three alternating forms in $\Omega$ have the following rows in coordinates $01,02,03,12,13,23$.

~~~text
0 0 0 1 4 0
0 1 3 0 4 2
1 0 4 0 0 0
~~~

Define a right action on $Y\times k$ by
$$
 (g,i)a=(g,i+1),\qquad (g,i)b=(g(E_i,0),i).
$$
It factors through $B$. To see this, read a word of level displacement $r$ starting at level zero. Its signed $b$-steps give vectors $u_j=\pm E_{i_j}$. Write $u=\sum_j u_j$. Reading it from level $l$ replaces these vectors by $S^l u_j$. If $r=0$ the fifth power acts trivially since $Y$ has exponent five. For $r\ne0$ the five starting levels exhaust $k$. The vector terms sum to zero. The internal central terms from the five copies vanish by the first identity below, and the terms between copies vanish by the second with $v=S^l u$.
$$
 \sum_{l=0}^4 \Omega(S^l v,S^l w)=0,\qquad
 \sum_{0\le j<t<5}\Omega(S^{jr}v,S^{tr}v)=0.
$$
[PairSupport.cpp](PairSupport.cpp) checks the first identity on basis pairs and the second on all 625 vectors and all four steps. No action of $S$ on $Y$ is required.

At level zero all marks multiply on the right by a single element $h\in Y$, of vector part $E_4-E_0+E_1=(3,0,4,4)$. The program checks this on the five factors of each $v_i$. We get a map of right $B$-sets
$$
 H\backslash B\longrightarrow (\langle h\rangle\backslash Y)\times k
$$
from the basepoint $(\langle h\rangle,0)$. A unique representative on the right has fourth vector coordinate zero. Its remaining three vector coordinates and three central coordinates are denoted $s$. Thus there are $5^7$ projected states.

At each level, take the 137 monomials in $s$ with individual exponents at most four and weighted degree at most five, using weights $(1,1,1,2,2,2)$. Pull these functions back to the edges of the star graph as in [StarCircuits §8](../notes/circuits/StarCircuits.md). Sum the value after each $a$-turn minus the value before it, for both signs of the turn. This gives a vector of 685 scalars on a closed loop. On a translated power the two stems cancel.

At any starting level a letter preserves the weighted polynomial filtration. A $b$-step adds a fixed vector. To restore the fourth vector coordinate to zero, multiply on the left by the power of $h$ with exponent equal to that new fourth coordinate, which depends only on the level and the signed letter. Central coordinates change by affine functions of the three vector coordinates. Every component of the path vector has weighted degree at most five as a function of its initial $s$, including after reduction by $s_i^5=s_i$.

Thus the 137 evaluations at the exponent tuples of those same monomials span all evaluations. The grid is downward closed, so in the multivariate binomial basis every coefficient is a linear combination of values at smaller or equal grid points. The same holds for differences from a fixed base value. When $x_q\ne0$ we can start at level zero since translating the start by a power of $q$ cycles the five copies and visits all levels. When $x_q=0$ all five levels are included and the subtracted vector is always the one at the original basepoint.

## Computing the possible totals

For each type $q$ let $w_q$ be the base path vector and let $D_q$ be the span of differences from it. The arbitrary-translate span is $D_q+k w_q$. In the single-target test, the program tests membership of $w_{q_*}$ in sums of either kind of space over all $2^{16}$ subsets. The full ranks are 202 and 191 respectively. Of the 8,008 subsets of size ten, 2,892 and 260 pass. Restriction to pivot coordinates of the total span is injective there, and membership of the target and the last three base vectors in that span is checked before restricting.

For the simultaneous test, let $I$ be a subset of types, and write $q_1,q_2,q_3$ for the last three roots of $L$. Define
$$
 \Gamma(I)=\left\{z\in k^3 :
   z_j=0\text{ for }q_j\notin I,\quad
   \sum_j z_j w_{q_j}\in\sum_{q\in I}D_q\right\}.
$$
Every relation supported in $I$ has its totals in $\Gamma(I)$ by the correction check. To compute this space, append three coordinates to the difference vectors, initially zero. Adjoin $(w_{q_j},e_j)$ for $q_j\in I$. The pivots supported entirely in the last three coordinates span $\Gamma(I)$. Store its projective points among the 31 in $k^3$. Inclusion of subsets gives inclusion of spaces.

The three type tests ask respectively whether $\Gamma(I)$ contains a point outside $\ker\Lambda=k(1,0,1)$, a two-dimensional subspace disjoint from that kernel except at zero, or all of $k^3$.

## Counting loops shared by several relations

Let $w(I)$ denote one of three additive costs on a set of types, counting each once. Use unit cost, root length or half the syllable count. The last cost multiplied by ten gives the cyclic boundary length. For a subspace $P\le k^3$ let $J(P)$ consist of those $q_j$ whose coordinate is nonzero somewhere on $P$.

For a single relation with nonzero obstruction, take $P$ to be the line of its totals. Its cost is at least $2w(I)-w(J(P))$ since types with zero total require at least two occurrences. Minimize over all $I$ and all lines in $\Gamma(I)$ outside the kernel.

**Two relations.** Identify their span with the plane $P$ of their totals, assuming the totals independent. Each supported loop then has a nonzero coefficient functional on $P$. For type $q$ let $h_q$ be the dimension of the span of its coefficient functionals. We have $h_q=1$ or $2$. There must be at least $h_q$ occurrences, and at least $h_q+1$ if the total functional vanishes since their sum is zero.

A type with $h_q=1$ disappears on exactly one of the six lines $l\le P$. Let $D_l$ be the set of types disappearing on that line. The six sets are disjoint, and the relation on that line shows that $l\subseteq\Gamma(I\setminus D_l)$. Hence the combined cost is at least
$$
 3w(I)-w(J(P))-
 \max\left\{\sum_{l\le P,\ \dim l=1} w(D_l):
  D_l\subseteq I\text{ pairwise disjoint},\quad
  l\subseteq\Gamma(I\setminus D_l)\right\}.
$$
This maximum permits every assignment meeting the displayed requirements, including ones that might fail to lift to actual relations.

The function `Drop::search` takes the six lines in turn. Its pool for each line consists of types that can disappear individually, by monotonicity of $\Gamma$. It tests subsets of the unused pool. If the full unused pool is admissible, it suffices to take it, since those types can be removed from later choices without reducing the total saving. Upper bounds on the saving use both the sum of the individual maxima and the weight of the union of the unused pools. A branch can be skipped if this upper bound cannot improve the current maximum. Likewise an upper bound on savings suffices if the resulting cost cannot improve the current minimum for the plane.

Minimize over $I$ with $P\subseteq\Gamma(I)$ to obtain a bound $b(P)$. For independent obstruction values take the minimum over planes meeting $\ker\Lambda$ trivially.

**Three relations.** When the totals span $k^3$, choose three relations with independent totals and identify their span with $k^3$. A supported loop disappears on exactly one of the 31 planes, the kernel of its coefficient functional. It therefore contributes to 30 plane costs. The combined cost is at least
$$
 \left\lceil\frac{\sum_{\dim P=2} b(P)}{30}\right\rceil,
$$
now including planes that meet $\ker\Lambda$ nontrivially.

## Replay

From `research/burnside-star`, run `bash rank/replay.sh` with Node.js 20 or later and a C++17 compiler. This runs the correction check and the projection. For the projection alone run the following with assertions enabled.

~~~bash
# From research/burnside-star
c++ -O3 -std=c++17 -Wall -Wextra rank/PairSupport.cpp -o /tmp/burnside-pair-support
/tmp/burnside-pair-support
~~~
