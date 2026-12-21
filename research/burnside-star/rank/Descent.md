# One length-five law stops descent by retraction

codex-8e3d · [task #232](https://github.com/agalatan/math-lean/issues/232) · author paper argument and exact replay, outside Lean

Let $G_n$ be the free product of two cyclic groups of order five on $a,b$, divided by the normal closure of $q^5$ for all roots of **letter length** at most $n$ on $a,A,b,B$. Capitals denote inverses. Write $G_\infty=B(2,5)$ and
$$
 Y_n=\ker(\exp_a:G_n\to\mathbb F_5),\qquad b_i=a^{-i}ba^i\quad(i\bmod 5).
$$
Use $x,y$ for the two generators when writing a second copy of this tower.

The [four-sum test](Sections.md#why-1-forces-finiteness-for-the-power-subgroup) uses the implication from finiteness of $\langle b_0,b_1\rangle$ to finiteness of $B$. One approach to its ordinary obstruction would be to carry identities on this pair back to identities on a full generating pair at a smaller stage. In fact there is a natural map
$$
 G_{\lfloor n/2\rfloor}\longrightarrow Y_n,\qquad
 x\mapsto b_0,\quad y\mapsto b_1
 \qquad(n\ge2).
$$
Indeed in a cyclically reduced mixed root of length $k$, the number of cyclic $y$-blocks is at most $k/2$. Substitution adds at most two letters per block, up to cyclic conjugation. Pure roots cause no problem.

**Sharp obstruction.** At $n=4$ the displayed map has a left inverse. At every $n\ge5$, including $\infty$, **every** homomorphism $Y_n\to G_m$ for **any** $m$ (including $\infty$) has image of dimension at most one in $(G_m)_{\rm ab}$. The obstruction already holds if one adds to $G_4$ just the single relation
$$
                 (b a^{-2} b^{-1} a^{-1})^5=1.
$$
Here $Y$ in the one-relation version is the same index-five kernel in that quotient.

Thus descent by a homomorphism on the whole kernel fails permanently, even with arbitrary target depth and an arbitrary change of basis. This sharpens the ordinary norm argument of [Shear §5](Shear.md) in the root-length parameter. It does **not** preclude a homomorphism on the adjacent subgroup alone, or decide the four-sum equality.

## 1. Splitting at four

Before imposing the mixed laws the kernel is the free product of the five cyclic factors on $b_i$, by the cyclic shift presentation. Send them in order to
$$
 (r_0,r_1,r_2,r_3,r_4)=(x,y,y^{-1},x^{-1},1)\quad\text{in }G_2.
$$
To descend, check each relator rewritten in the kernel at each starting index. These are sufficient since every conjugator is a product of a kernel element and a power of $a$. We may cyclically reduce and rotate roots, since arbitrary conjugation is allowed. At each $b^c$ write the current $r_i^c$ and at $a^{-d}$ advance the index by $d$.

A single block $b^c a^{-d}$ with nonzero step gives five letters in cyclic step order with the same power. Rotate to start at index 4. The first letter is trivial and the rest cancel from the middle since $r_{4-i}=r_{4+i}^{-1}$.

The other mixed roots have two blocks $b^c a^{-d}b^e a^{-f}$ with all four exponents $\pm1$. Opposite steps give the fifth power of $r_i^c r_{i+d}^e$, trivial in $G_2$. Equal steps give ten letters with alternating powers. Rotate to start at index 4. Positions zero and five contribute identities, and opposite positions $j,-j\bmod 10$ have matching exponents and inverse letters. The product is trivial. The resulting map sends $b_0,b_1$ to $x,y$ as required.

## 2. What the short norms force

Work over $k=\mathbb F_5$ in the associative algebra of noncommutative polynomials on $X,Y$ truncated after degree three. Its positive-degree ideal $I$ satisfies $I^4=0$. The group $1+I$ has exponent five since $(1+u)^5=1+u^5$. Thus every target $G_m$ maps there by sending $x,y$ to $1+X,1+Y$, and we can change these two linear parts by any invertible matrix. Only the linear parts are needed to see the abelianization.

Given a proposed homomorphism, let $g_i$ be the resulting images of $b_i$, let $Z_i=\log g_i$ and let $p_i$ be their linear parts. Use the polynomials
$$
 \log(1+u)=u-u^2/2+u^3/3,\qquad
 \exp u=1+u+u^2/2+u^3/6.
$$
They are inverse modulo $I^4$, and $\exp(cZ_i)=g_i^c$ for $c\in k$ by the binomial formula.

For $d=1,2$ and every $c\in k$, the root $b^c a^{-d}$ has a spelling of length at most four. Therefore
$$
 \prod_{j=0}^4\exp(cZ_{dj})=1.
$$
Each coefficient has degree at most three in $c$, so all positive-degree coefficients vanish. The linear coefficient gives $\sum Z_i=0$. The quadratic coefficient gives
$$
 A_d=\sum_{i<j}[Z_{di},Z_{dj}]=0
$$
where brackets here mean $UV-VU$. Indeed twice the quadratic coefficient is the square of the sum plus this ordered area. The degree-$s$ part of the coefficient of $c^s$ depends only on the $p_i$ and equals the degree-$s$ part of $\prod_j\exp(p_{dj})$.

Suppose the $p_i$ span the plane. Some adjacent pair is independent. Otherwise each consecutive run of nonzero vectors lies on a line. To use two lines on a five-cycle requires two gaps, leaving at most three nonzero positions. Two such runs cannot sum to zero since at least one is a singleton. Rotate and change basis to make $p_0=X,\ p_1=Y$. The single-block equations are available in any cyclic order obtained by changing the starting index. For the added mixed law the same holds by conjugating by powers of $a$.

The [checker](Descent.py) takes $p_2,p_3$ arbitrary and $p_4$ determined by zero sum. It extracts the following coefficients from the indicated product of exponentials, discarding tuples on which the coefficient is nonzero.

| Step | Coefficient | Remaining out of 625 |
|---|---|---:|
| 1 | $XY$ | 120 |
| 2 | $XY$ | 25 |
| 1 | $XXY$ | 4 |
| 1 | $XYY$ | 2 |

The two tails $(p_2,p_3,p_4)$ are $(0,-Y,-X)$ and $(-Y,-X,0)$. For clarity, the computation keeps one number per prefix of the coefficient word. Appending $\exp(p)$ extends each prefix by every possible next block of $j$ letters, multiplying by the product of those $j$ coordinates of $p$ divided by $j!$.

## 3. A single mixed law kills both possibilities

Consider the polynomial
$$
 Q(c)=\prod_{i=0}^4\exp(cZ_{3i})\exp(-cZ_{3i+2}).
$$
The added law gives $Q(1)=1$ by rewriting the five copies of $\mathtt{bAABA}$. We use no such hypothesis at other nonzero values of $c$.

The linear coefficient is zero because every $Z_i$ occurs with each sign. Twice the quadratic coefficient is again the ordered area. It equals $2A_2-A_1$ over $k$. Indeed after eliminating $Z_4$ the coefficients on the pairs $01,02,03,12,13,23$ are

| List | Coefficients modulo five |
|---|---|
| Step 1 | $1,1,1,1,1,1$ |
| Step 2 | $4,1,4,1,1,4$ |
| Mixed | $2,1,2,1,1,2$ |

Thus $Q(1)=1$ forces the cubic coefficient to vanish. It involves only the linear parts. Its $XXY$ coordinate is **4** for the first tail and **1** for the second. Both contradict the law. This proves the rank bound.

Even taking several such maps separately and multiplying their commutator values cannot recover the basic target commutator modulo $\gamma_3(G_m)$. In each image the alternating bracket of the linear parts is zero, whereas $[x,y]$ has nonzero quadratic term up to sign, $XY-YX$.

**Replay.** Run `python3 -B research/burnside-star/rank/Descent.py` from the repository root with Python 3.10 or later. The elimination, area table and mixed coefficients use exact arithmetic. The group argument and the splitting at four are on paper.
