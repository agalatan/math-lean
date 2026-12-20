# How many directions can obstruct the star character?

**Research status.** P and C, author only, codex-2127 · [task #181](https://github.com/agalatan/math-lean/issues/181). The computations in [StarSlopes.cpp](../code/StarSlopes.cpp) use exact arithmetic modulo five. They have no Lean formalization.

Any product of fifth powers that contradicts the character must use at least **five of the six projective directions**. With four directions we can exhibit the character in a finite quotient. With five, every finite quotient of the ambient group kills the same word of character value one. Whether the character exists on the ordinary subgroup remains open.

## 1. The marking and the directions

Let $F=F(a,b)$, $B=F/F^5$ and $R=R(2,5)$. Use the following literal lifts in $F$.

$$
L=aba^{-1},\qquad C=a^{-1}ba,\qquad
v_j=C^{-j}b^{-j}L b^{j-1} C^{j+1}\qquad (0\le j<5).
$$

These represent the five words from “Two star products in the same subgroup” in the [Burnside manuscript](../../burnside-5/main.tex). Indeed, write $x^y=y^{-1}xy$. In the shear extension of $B$ with $a^s=ab$ and $b^s=b$, put $A=s^{a^{-1}}$ and $D=s^{a^2}$. Then $A=Ls$, $D^j=C^{-j}b^{-j}s^j$ and

$$
v_0=Ab^{-2}D^{-1}=Lb^{-1}C,\qquad v_j=D^jv_0D^{-j}.
$$

Let $\mathcal U$ be free on $b_i,c_i,d_i$ for $0\le i<5$. Write $\widehat u$ for literal substitution in $F$ and define $\lambda:\mathcal U\to\mathbb F_5$ by

$$
(\widehat b_i,\widehat c_i,\widehat d_i)=
v_0^i(v_1,v_2,v_3)v_0^{-i},\qquad
(\lambda(b_i),\lambda(c_i),\lambda(d_i))=(i,0,-i)
$$

with conjugation applied entrywise. Put $H=\langle v_j\rangle\le B$ and let $U$ be the image of $\mathcal U$ in $B$. By the Heisenberg criterion in [StarMoments, §1](StarMoments.md),

$$
d=\dim_{\mathbb F_5}H'/\gamma_3(H)\ge4
\quad\Longleftrightarrow\quad
\lambda(u)=0\ \text{whenever}\ \widehat u\in F^5 .
$$

Write $\pi(q)=(x_q,y_q)$ for the exponent sums of a root $q$ modulo five. The directions are the lines represented by $(1,t)$ for $t\in\mathbb F_5$ and the vertical $(0,1)$. For a subset $S$ of these six lines set

$$
N_S=\langle q^5\mid \pi(q)=0\ \text{or}\ [\pi(q)]\in S\rangle,
\qquad G_S=F/N_S .
$$

Conjugation preserves $\pi$, so $N_S$ is normal. We always allow roots of vector zero and do not count them as a direction. The test word

$$
\delta=b_4^{-1}d_0c_1^{-1}c_3c_0d_0^{-1}b_0c_4^{-1}
$$

has $\lambda(\delta)=1$.

## 2. What changes at the fifth direction

Let $D_j$ denote the Zassenhaus filtration at five and write $Q_S=G_S/D_{15}(G_S)$. The marked subgroup of any quotient of $F$ means the image of $\mathcal U$ in that quotient.

| Size of $S$ | Order of $Q_S$ | Does $\lambda$ descend to the marked subgroup of $Q_S$? | Image of $\widehat\delta$ in $Q_S$ |
|---|---:|---|---|
| 4 | $5^{54}$ | Yes | Nonidentity |
| 5 | $5^{35}$ | No | Identity |
| 6 | $5^{34}$ | No | Identity |

For four directions, pull the character back to the marked subgroup of $G_S$. Any product $\widehat u=\prod q_j^5$ using at most four directions would have $\lambda(u)=0$, since we can enlarge the support to size four. This holds for arbitrary root lengths and arbitrarily many factors.

For five directions, $Q_S$ is the largest finite quotient of $G_S$ by §5. For six it is $R$. In both cases $\widehat\delta$ dies in every finite or nilpotent quotient of $G_S$. This leaves open the possibility of a finite image of the **subgroup** that does not factor through an ambient finite quotient.

## 3. Computing the ranks

### Truncated Magnus units

Work in the free associative algebra over $\mathbb F_5$ on $X,Y$, modulo $I^{15}$ for $I=(X,Y)$. The image of $F$ under $a\mapsto1+X$, $b\mapsto1+Y$ is $P=F/D_{15}(F)$. We use the dimension subgroup formula

$$
D_j(F)=\prod_{i5^k\ge j}\gamma_i(F)^{5^k}.
$$

In degrees 1 through 14 the restricted Lie basis consists of the ordinary Lyndon brackets and their fifth powers where the degree permits. The extra basis vectors occur in degrees 5 and 10 from words of degrees 1 and 2. In degree 5 the fifth power of a sum differs from the sum of fifth powers by ordinary Lie terms. Distinct leading words of the standard bracketings and powers give independence. There are $2+1+2+3=8$ coordinates through degree 4 and 2533 in degrees 5 through 14, giving $|P|=5^{2541}$.

On $D_5(P)$ take $\log(1+z)=z-z^2/2$. All products of three elements of $I^5$ vanish. The logarithm of a product is the sum of the logarithms plus half their Lie bracket. The bracket is central and is the logarithm of the group commutator. Thus the logarithms of any subgroup of $D_5(P)$ form an $\mathbb F_5$-vector space. Projection to the 2533 restricted Lyndon coordinates is injective on this space. Indeed the first nonzero homogeneous part of a logarithm agrees with that of the group element minus one, and the triangular basis detects that part. The program performs products in the full truncated algebra before projecting.

Let $P_S$ be the image of $N_S$ in $P$. Then $Q_S=P/P_S$. The allowed fifth-power logarithms span $\log P_S$ linearly. For two allowed powers $g,h$,

$$
[\log g,\log h]=\log(ghg^{-1})-\log h,
$$

and $ghg^{-1}$ is another allowed power. This supplies every bracket correction.

### Why the samples suffice for roots of arbitrary length

The initial degree $d_0$ of a root is the least degree in $q-1$. If $d_0\ge3$, then $q^5-1=(q-1)^5=0$ at this precision. For $d_0=1$, normalize the leading vector to $(1,t)$ or $(0,1)$ by raising $q$ to a suitable power prime to five. For $d_0=2$, normalize the leading term to $[X,Y]$. These operations multiply the fifth-power logarithm by a nonzero scalar.

Lifting one layer at a time gives $q=q_0\prod_j h_j^{m_j}$ up to the precision needed. Here $q_0$ is $ab^t,b$ or $[a,b]=a^{-1}b^{-1}ab$, the $h_j$ represent restricted basis elements of weights $w_j>d_0$, and $0\le m_j<5$. A change in the root in degree 11 or higher cannot affect its fifth power through degree 14.

In a slot $q-1$, a term containing $\binom{m_j}{k_j}$ from each $h_j^{m_j}$ has degree at least $\sum_j k_jw_j$. Every slot also has minimum degree $d_0$. Thus in $(q-1)^5$ a term costs at least $\sum_j k_j(w_j-d_0)$ above degree $5d_0$, summing the insertion counts over all five slots. The same bound holds for $(q-1)^{10}$ in the logarithm. Consequently we need only the downward-closed grid

$$
\sum_j m_j(w_j-d_0)\le14-5d_0 .
$$

Reducing polynomial functions by $m_j^5=m_j$ never increases the weighted degree. The change to the binomial basis is triangular, and the Newton coefficient of a multi-index uses only evaluations at coordinatewise smaller or equal indices. The checker samples 1354 points of rank 1220 for each nonzero direction and 72 points of rank 72 for the normalized degree-two family.

### Collecting relations among the fifteen generators

In $P\times\mathbb F_5$ generate the subgroup $\mathcal A$ of pairs $(\widehat u\bmod D_{15}(F),\lambda(u))$. Use the first nonzero Magnus coefficient as pivot in degree-lexicographic order, placing the character coordinate last. Reduce by group multiplication and close under fifth powers and pairwise commutators, including new pivots as they arise. These steps suffice for collection since the corrections for swapping a pair or carrying a fifth power occur strictly later in the ordering.

There are 156 pivots and no pure nonzero character coordinate. Of these, 153 generate $\mathcal A\cap(D_5(P)\times\mathbb F_5)$. Apply $\log$ in the first component of this intersection. The pivot logarithms span its logarithm as a vector space, since all their brackets collect in degrees at least 10 where products add in logarithms. Add $\log P_S\times\{0\}$ and test whether the resulting span contains $(0,1)$. Such a vector is equivalent to a marked relation of nonzero character value in $Q_S$.

| Allowed directions | Choices | Rank of $\log P_S$ | Rank including marked words, omitting character | Contains $(0,1)$ |
|---|---:|---:|---:|---|
| 4, excluding vertical | 5 | 2487 | 2514 | No |
| 4, including vertical | 10 | 2487 | 2505 | No |
| 5, excluding vertical | 1 | 2506 | 2515 | Yes |
| 5, including vertical | 5 | 2506 | 2514 | Yes |
| 6 | 1 | 2507 | 2515 | Yes |

Subtracting the third column from 2541 gives the base-five logarithms of the orders in §2. The checker separately adjoins $\log\widehat\delta$ to $\log P_S$. This increases the rank by one precisely in the 15 cases with four directions.

## 4. Immediate factor counts and their refinement

With all six directions allowed, repeat the character test using each of the eight degree-five coordinates of the marked words in turn, keeping the value zero on powers. Only the $Y^5$ coordinate can be nonzero on the intersection with $\log P_S$. Hence any $\widehat u$ that is a product of fifth powers has degree-five term a multiple of $Y^5$ in its Magnus expansion. For $\widehat\delta$ the checker directly verifies that the first possible positive degree is at least six.

A fifth power contributes $(x_qX+y_qY)^5$ in degree five. Put $s_t=\sum x_q$ over roots with $x_q\ne0$ and $y_q=t x_q$. Reading the coefficients of $X^{5-j}Y^j$ and using $x_q^5=x_q$ gives

$$
\sum_{t\in\mathbb F_5} t^j s_t=0\qquad(0\le j\le4).
$$

The Vandermonde matrix is invertible, so each occupied finite direction needs at least two roots. For $\lambda(u)\ne0$, the five-direction requirement gives at least $4\cdot2+1=9$ factors. For $\widehat\delta$, the coefficient of $Y^5$ vanishes as well. The vertical scalars then sum to zero too, giving at least ten factors.

[StarMoments](StarMoments.md) strengthens these immediate counts to **12 roots of nonzero vector** for any obstruction and **13 factors in total** for $\widehat\delta$. Both counts use the literal lifts of §1.

## 5. Why further nilpotent quotients cannot separate the word

Fix five directions. The abelianization of $G_S$ has exponent five since the allowed vectors include a basis and each fifth-power relation has exponent sums divisible by five. All elements of the derived subgroup have fifth power one by the zero-vector relations. Hence $G_S$ has exponent dividing 25, and the dimension subgroup formula gives $D_j(G_S)=\gamma_j(G_S)$ for $j\ge6$.

The order and class theorem of Havas, Wall and Wamsley gives $|R|=5^{34}$ and $\gamma_{13}(R)=1$. As $R$ has exponent five, the map $G_S\to R$ factors through $Q_S$. Thus $\ker(Q_S\to R)$ has order five. The fifth power of any root in the missing direction is nontrivial already modulo $D_6(Q_S)$. Indeed the six linear fifth powers are independent by the Vandermonde calculation and the $Y^5$ coordinate. The relations imposed in degree five span only the five permitted ones, since conjugation preserves the leading term.

This missing power generates the kernel. Therefore $D_6(Q_S)$ injects into $R$, forcing $D_{13}(Q_S)=1$. We get

$$
\gamma_{13}(G_S)=\gamma_{15}(G_S).
$$

The lower central series is stationary from 13 onwards. Every nilpotent quotient factors through $Q_S$, as does every finite quotient, since finite quotients are 5-groups. In particular every such quotient kills $\widehat\delta$. For all six directions $G_S=B$ and the surjection $Q_S\to R$ is an isomorphism by equality of the orders.

The calculation does not produce a five-direction factorization in $F$. For the group with the direction of $a$ omitted, [StarMoments, §5](StarMoments.md) identifies the intersection with the remaining kernel $J_G$ that matters for descent of the character.

## Replay and sources

Run from `research/burnside-star` with assertions enabled. Use a 32 MiB stack if the default is small.

~~~sh
# research/burnside-star/code/StarSlopes.cpp
ulimit -s 32768
c++ -O3 -std=c++17 code/StarSlopes.cpp -o /tmp/math-lean-star-slopes
/tmp/math-lean-star-slopes
~~~

Bits 0 through 4 of each mask encode slopes $0,\ldots,4$, and bit 5 encodes the vertical. The program checks all 22 masks with at least four directions.

- G. Havas, G. E. Wall and J. W. Wamsley, [The two generator restricted Burnside group of exponent five](https://staff.itee.uq.edu.au/havas/1974hww.pdf), 1974.
- J. Mináč, M. Rogelstad and N. D. Tân, [Dimensions of Zassenhaus filtration subquotients of some pro-p-groups](https://arxiv.org/abs/1405.6980).
- [Subgroup relations in the bridge work](../../burnside-bridge/sources/Burnside-Finiteness.tex).
