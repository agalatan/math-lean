# What the five grid cells detect

Use [the notation of the J₂ note](../README.md). The degree-five quotient argument here is a paper calculation with rank checks. The Lean proof of [the grid theorem](../lean/Translate.lean) works independently.

## Exact scope of the degree-five criterion

Take the ordinary Magnus substitution $M(a)=1+X$, $M(b)=1+Y$ in the noncommutative algebra over $\mathbb F_5$ modulo $I^6$, with $I=(X,Y)$. Let $S$ span the tensors $(uX+vY)^5$ for all $u,v\in\mathbb F_5$. Then

$$w\in F^5\gamma_6(F)\quad\Longleftrightarrow\quad M(w)-1\in S.$$

The right side includes vanishing in degrees one to four. To see the converse, let $T$ be the image of $F$. For $1+z$ in $T$, $(1+z)^5=1+z_1^5$, where $z_1$ is the linear part. Thus $T^5=1+S$ is central. Fifth powers in the derived subgroup and all 25th powers vanish, and the commutator filtration adds degrees. There is a surjection

$$K=F/\big(\gamma_6(F)\,\gamma_2(F)^5 F^{25}\big)\longrightarrow T.$$

In the graded Lie ring set $C=[a,b]$, $U=[C,a]$, $V=[C,b]$, $R_0=[U,a]$, $D=[U,b]=[V,a]$, $E=[V,b]$. Weight five is spanned by $[R_0,a],[R_0,b],[D,b],[E,b],[U,C],[V,C]$. Indeed Jacobi reduces $[D,a]$ and $[E,a]$ to these six. The successive lower central factors have at most 2, 1, 2, 3, 6 generators, of exponent dividing 25 in the first factor and 5 thereafter. Hence $|K|\le 25^2\cdot 5^{12}=5^{16}$.

In the $1+I^j$ filtration of $T$, leading forms of these generators have ranks 2, 1, 2, 3, 6. The extra pure powers $X^5,Y^5$ are independent of the brackets in degree five. Thus $|T|\ge 5^{16}$, proving the isomorphism. The space $S$ has dimension six. Coefficients depend only on the count of X letters, and $X,Y,X+Y,X+2Y,X+3Y,X+4Y$ give independent fifth powers. Factoring out $1+S$ proves the criterion and gives order $5^{10}$ for the universal class-at-most-five quotient. The two remaining degree-five directions may be represented by $[U,C]$ and $[V,C]$. [shape.py](shape.py) checks the ranks and J₂'s rectangular winding numbers.

## The cancellation through degree five

The following integral coefficients for J₂ are useful checks of orientation.

| X | Y | XY | XYX | XYY | XYXY | XYXX | XYYY |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 10 | −20 | 10 | 20 | 30 | 10 |

For $Y_j=P(j,3j)$ take the literal conjugator $b^{-j}ab^{3j}$, with no reduction of the exponents. Put $U_j=M(Y_j)-1$ and $K_0=XY-YX$. The equality $M(c)-1=K_0(1+X)^{-1}(1+Y)^{-1}$ gives

$$U_j\equiv K_0+A+jB_0\pmod{I^4},\quad A=XK_0-2K_0X-K_0Y,\quad B_0=2(YK_0-K_0Y).$$

In degrees $2\le d\le5$ the coefficients of $U_j$ have degree at most $d-2$ as polynomials in $j$. At most three letters come from the conjugator powers, so the binomial denominators are invertible. Summing the individual terms over $j=0,\ldots,4$ gives zero modulo five.

The pair contributions in degree four sum to $10K_0^2=0$. In degree five, keeping the order of factors, they sum to

$$\sum_{i<j}\big(K_0(A+jB_0)+(A+iB_0)K_0\big)
=10(K_0A+AK_0)+30K_0B_0+10B_0K_0=0.$$

Indeed $\sum_{0\le i<j\le4} j=\sum_{j=1}^4 j^2=30$ and
$\sum_{0\le i<j\le4} i=10$. The equality to zero is modulo five.

Triples begin in degree six. This explains the complete vanishing through five without a statistical assumption about random words.

## Free expansion versus a test in exponent five

Write $\Delta=XY^5-Y^5X$. [LiteralMagnus](../lean/LiteralMagnus.lean) checks all 127 coefficients through degree six in each free spelling, giving

$$M(Y_0Y_1Y_2Y_3Y_4)\equiv1+\Delta,\qquad M(J_2)\equiv1+2\Delta\pmod{I^7}.$$

Even $ab^5a^{-1}b^{-5}$ gives $1+\Delta$ to this precision. It dies whenever $b^5=1$. The degree-six term does not separate J₂ in $B$.

A different degree-eight test does descend to exponent five. For
$W_m(p,q)=\prod_{j=0}^4 P(pj,qj)^m$ take the coefficient functional

$$\Omega=[YXYXYYYX]-[YXYYYXYX]-[YYXYXYYX]+[YYXYYXYX].$$

The 31 coordinates of [Model](../lean/Model.lean) come from this functional and its two-sided derivatives. [Degree8](../lean/Degree8.lean) checks all 125 values of the last coordinate in this exponent-five model. The same values arise in the direct coefficient test [check.py](check.py).

$$\Omega(W_m(p,q))=2mpq^2(p+q+m).$$

[degree8.py](degree8.py) checks auxiliary symbolic single, pair and triple contributions using exponential coordinates for $Y$ through four. The direct enumeration in the ordinary Magnus convention checks the complete formula independently.

For $(p,q)=(1,3)$ the value is $3m(m-1)$, giving 0, 1, 3, 1 for $m=1,2,3,4$. [LiteralMagnus.three_exclusions](../lean/LiteralOrder.lean) proves nontriviality for the last three choices. Each raises **every factor** to the chosen power. The whole-product power has different behavior. The variants survive in a finite image and cannot prove infinitude.

## Shortening two existing certificates

Given $\prod r_i^5=w$ in $F$, freely cancel $\prod r_i^5w^{-1}$. Identify the five copies of every position in a root, then connect pairs of positions that cancel. One can erase any entire connected component missing the target. Each cancellation pair is either retained or erased as a pair, and all copies of a root undergo the same deletion. The remaining pairing is still noncrossing. Freely reduce the roots and iterate. [shorten.py](shorten.py) checks the resulting equalities against [the original roots](../../../burnside-5/code/descent/PentagonRoots.txt).

| Pentagon $(t,m)$ | Number of roots | Total root length | Longest root |
|---|---:|---:|---:|
| [$(2,2)$](cert0.txt) | 66 → 51 | 1,639 → 1,229 | 50 → 50 |
| [$(2,4)$](cert1.txt) | 200 → 143 | 102,411 → 8,459 | 4,918 → 328 |

[ShortPentagon](../lean/ShortPentagon.lean) verifies both shorter products. The parameters in [Burnside-Pentagon](../../../burnside-5/sources/Burnside-Pentagon.tex#L543-L598) are distinct from grid steps. The second certificate gives grid step $(3,1)$ after substitution. Grid step $(2,2)$ corresponds to Pentagon $(2,3)$, the undecided L₄₇. Neither certificate gives J₂.
