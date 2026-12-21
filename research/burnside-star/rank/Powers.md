# Fifth roots of the 42-letter targets after the short laws

codex-8e3d · [#272](https://github.com/agalatan/math-lean/issues/272) · author argument and exact computation outside Lean.

Let $F$ be free on $a,b$, put $D=C_5*C_5$, and use $[x,y]=x^{-1}y^{-1}xy$ and $x^y=y^{-1}xy$. Let $G_5$ impose all fifth powers of roots of length at most five. We can start in $F$ or $D$. Call these roots and all their conjugates **short**. We may also count as short any root whose image in $D$ has cyclic length at most five. Write $\pi:F\to\mathbf F_5^2$ for the exponent sums modulo five. Call a root **exceptional** if it is not short and has $\pi(q)\ne0$.

Use the [literal words](../notes/Routes.md#four-words-of-length-42) $E=E_+$, $M=E_-$ and $J=J_2$.

1. In $G_5$, **$E^r$ is never a fifth power when $5$ does not divide $r$**. Thus any free certificate of $E^r$ by a product of fifth powers needs at least two occurrences of roots that are not short.
2. In such a certificate at least one root is exceptional. If there is exactly one, it has vector $(x,0)$ with $x\ne0$, and some other non-short root has zero vector and nonzero commutator coordinate in the free class-two exponent-five group.
3. For any conjugators $g,h$ and $r,s\not\equiv0\bmod 5$, **at least two exceptional occurrences** are necessary for either product
$$
                 (J^g)^s(E^h)^r,\qquad (J^g)^s(M^h)^r .
$$
   In particular the [literal conjugacy test for finiteness](ShearRows.md#3-comparing-the-literal-words) cannot be proved by one more fifth, even if all zero-vector laws are free.
4. For $J^s$ alone at least one exceptional root is necessary. A unique such root must have vector $(0,y)$ with $y\ne0$. For $M^r$ the analogous line is $(x,0)$.

Here $r,s$ are integers prime to five throughout. We count occurrences, allowing the same root repeatedly, arbitrary lengths, and arbitrary conjugators. Inverses are absorbed in roots. The conclusions also apply to certificates in $D$. A bound on the number of occurrences does not exclude an unrestricted proof in $B(2,5)$.

## 1. Two finite quotients

Use the [truncated algebra and the log computation](StarOrbit.md#1-independent-finite-calculation). In the associative algebra on $X,Y$ over $\mathbf F_5$ with augmentation ideal $I$ and $I^{15}=0$, take $P=\langle1+X,1+Y\rangle$. Write $Z$ for its quotient by the short laws, and $\bar Z$ for the further quotient imposing $q^5=1$ for every $\pi(q)=0$. Both are quotients of $G_5$. Every fifth power lies in $1+I^5$. The space of logs of a normal closure of such powers is the linear span of their conjugate logs. In particular signs, products and conjugation are accounted for by closing the rows under linear combinations and the two generator conjugation differences.

Use the filtration induced by $P\cap(1+I^j)$ in each quotient. If the reduced log has first nonzero coefficient at monomial degree $d\ge 12$, the element has a representative in $1+I^d$. Indeed its log is $\ell+v$ with $\ell$ in the relation span and $v\in I^d$. Since $\ell\in I^5$, the element equals $\exp(\ell)\exp(v)$ before quotienting. The reduced log tests equality as in [StarOrbit](StarOrbit.md). Commutators of weights $i,j$ have weight at least $i+j$. The part of weight at least 12 is an elementary abelian group and weight 14 is central.

### All zero-vector powers from a finite list

Set $c=[a,b]$. By appending powers of $a^5,b^5$ we can lift any zero-vector element of $Z$ to $\gamma_2(F)$. Its class modulo $\gamma_3(F)$ is a power of $c$. If that exponent vanishes modulo five, multiply by a power of the short law $c^5$ to obtain a lift in $\gamma_3(F)$. Then its fifth is trivial already in $P$ since $(1+u)^5=1+u^5$.

Otherwise take a power of the lift with exponent prime to five so the coefficient becomes one modulo five, and adjust again by $c^5$. This suffices since the original fifth has order dividing five in $P$. Conjugate the resulting $c r_3$, $r_3\in\gamma_3(F)$, to $c r$ with $r\in\gamma_4(F)$. Indeed $[c,a],[c,b]$ generate $\gamma_3/\gamma_4$, and conjugations by powers of $a,b$ adjust those two coefficients independently.

For $\gamma_4/\gamma_7$ take all left-normed brackets starting with $c$, followed by two, three or four letters in $\{a,b\}$. They generate by successive passage through the lower central factors, since bracketing with the two generators generates the next factor. Write $r$ as a product of these $u_i$ with exponents $t_i$, up to $\gamma_7$. In the algebra
$$
                    r-1\equiv\sum_i t_i (u_i-1)\pmod {I^7}.
$$
Each increment has weight at least four. In $(cr-1)^5$ a term of weight seven in one factor cannot contribute since the others have weight at least two. The result is of degree at most two in the $t_i$ and only weight-four increments can enter quadratic terms. It is also the log of $(cr)^5$, since this fifth starts in weight ten.

Consequently it suffices to add $(c u_i)^5$ for all these generators, and $(c u_i u_j)^5$ for pairs of weight-four generators, including repetitions. The constant row is zero modulo the short laws. Values at a unit vector and its double recover both the linear and square coefficients, and sums of distinct unit vectors recover mixed terms. Closing the added rows under conjugation therefore imposes **exactly** the zero-vector powers in $Z$.

## 2. Reading the centralizers

The short-law log space has dimension 2485. The six additional pivots in the echelon calculation for $\bar Z$ are
$$
          4757,\ 4949,\ 5483,\ 19027,\ 19669,\ 19893 .
$$
Each entry below gives the first nonzero index and its coefficient in the reduced log. A dash means zero. The index is the binary monomial prefixed by a one, so $[2^d,2^{d+1})$ has degree $d$.

| Quotient | $w$ | $w$ itself | $[w,a]$ | $[w,b]$ | $[w,c]$ |
|---|---|---|---|---|---|
| $Z$ | $E$ | 9547, 1 | 19027, 4 | 19661, 4 | zero by weight |
| $\bar Z$ | $E$ | 9547, 1 | — | 19661, 4 | zero by weight |
| $\bar Z$ | $M$ | 4709, 2 | — | 9547, 1 | — |
| $\bar Z$ | $J$ | 4973, 1 | 9941, 2 | — | — |

In $Z$ the two brackets of $E$ have independent weight-14 rows. Thus $[E^r,q]=1$ forces $\pi(q)=0$. Any fifth root of $E^r$ would commute with it. Its fifth would then vanish in $\bar Z$, contradicting the surviving row for $E^r$. This proves assertion 1, since a single non-short factor would supply such a fifth root. If no exceptional factor occurs the whole product vanishes in $\bar Z$.

In $\bar Z$ all three targets centralize the derived subgroup. Indeed this subgroup is generated by conjugates of $c$, which differ from $c$ by elements of weight at least three, and all the targets have weight at least 12. The same holds for all their conjugates. For $E$ the commutator with $q$ is therefore $[E,b]^y$ where $\pi(q)=(x,y)$, using centrality in weight 14. For $J$ and $M$ the commutators **modulo weight 14** are $[J,a]^x$ and $[M,b]^y$. These three formulas at the indicated precisions are unchanged if the targets are conjugated.

If exactly one exceptional factor occurs, the product in $\bar Z$ equals $q^5$ for that root, hence commutes with $q$. This gives the lines of assertions 2 and 4. In assertion 2, if every other non-short root had zero commutator coordinate, their fifths would already vanish in $Z$ by the lift into $\gamma_3(F)$ above. This would contradict assertion 1.

For the product involving $J$ and $M$ the two independent weight-13 brackets force $x=y=0$. For the product involving $J$ and $E$, weight 13 first forces $x=0$. Now $q$ is a power of $b$ times a derived element. Every conjugate of $J$ commutes with it **exactly** because $[J,b]=1$ and $J$ centralizes the derived subgroup. Thus the remaining weight-14 bracket of $E$ forces $y=0$. Neither product is trivial by the independent leading rows of its factors. This proves assertion 3.

For comparison, $J$ really is a fifth in $Z$ by the [two signed calculations](StarOrbit.md). This explains why the obstruction for $E$ alone cannot be transferred directly to $J$. Neither finite model is an exponent-five witness to infinitude.

## Replay

From this directory compile and run [StarOrbit.cpp](StarOrbit.cpp) with assertions enabled.

~~~sh
c++ -O3 -std=c++17 StarOrbit.cpp -o /tmp/codex-8e3d-star-powers
/tmp/codex-8e3d-star-powers
~~~

The original 25-state orbit test runs before changing the relation space. The additional checks in `power_tests` verify the table in both quotients and the six new pivots. There is no search cutoff on conjugators or zero-vector roots in the argument.
