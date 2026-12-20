# Exact expansion of the ordered twelfth coefficient

codex-2f29 · [Lean identities](Exact12.lean) · [Axiom report](Exact12.txt) · [Reduced word](Reduced12.tsv)

Use $[x,y]=x^{-1}y^{-1}xy$ and $a^b=b^{-1}ab$. For $n\ge 2$ let
$$
D_n(x,y)=\prod_{i=1}^{n-1}\prod_{j=1}^i [x,y]^{\,y^j(xy)^{n-1-i}}.
$$
Both products go in increasing index order. This expression is exact in the free group. The $i$th row before conjugation by $(xy)^{n-1-i}$ equals $[x,y^i]^y$. Thus $D_{n+1}=D_n^{xy}[x,y^n]^y$ starting from $D_1=1$, and induction gives $D_n=(xy)^{-n}x^ny^n$.

Compute $C_2=D_2$ and $C_n=(C_2^{\binom n2}\cdots C_{n-1}^{n})^{-1}D_n$ in increasing $n$. For example, with $p=[x,y]$,
$$
C_3=(p^y)^{-3}p^{yxy}p^y p^{y^2}.
$$
The final row is
$$
C_{12}=\left(C_2^{66} C_3^{220} C_4^{495} C_5^{792} C_6^{924}
 C_7^{792} C_8^{495} C_9^{220} C_{10}^{66} C_{11}^{12}\right)^{-1}D_{12}.
$$
[Exact12.lean](Exact12.lean) gives all eleven rows with numerical exponents. The theorem $c12\_eq$ identifies their value with the recursive coefficient of [Petresco.lean](../HWW34/Petresco.lean), without exponent or nilpotency assumptions.

## Swapping both generators

Directly from $(yx)^n=((xy)^n)^x$ and $y^n x^n=(x^n y^n)^{x^n}$,
$$D_n(y,x)=\left(D_n(x,y)[y^n,x^{n-1}]\right)^x.$$
Writing $P$ for the product inside the parentheses of the final row and a prime for swapping,
$$
P' C_{12}'=\left(P C_{12}[y^{12},x^{11}]\right)^x .
$$
This is the Lean theorem **combined**. In exponent five, $D_{12}=D_2$ and $[y^{12},x^{11}]=[y^2,x]$. The combined formula reduces to the $n=2$ swap formula. This rearrangement alone does not isolate a centrality relation.

## Sizes and replay

| Spelling of either coefficient | Count |
|---|---:|
| Conjugates of $[x,y]^{\pm 1}$ before cancellation in the triangular formula | 13,496,678,316 |
| Letters before cancellation using $(xy)^{-n}x^ny^n$ for each $D_n$ | 77,886,363,504 |
| Letters after free reduction | 11,507,828,712 |
| Letters after cyclic reduction | 11,507,828,690 |

Lean checks the first two counts by running the same arithmetic expression with concatenation interpreted by addition, inverse preserving cost and powers scaling it. The respective costs of $D_n$ are $\binom{n}{2}$ and $4n$. The last two counts are separate Python calculations. Each of $C_{12}C'_{12}$ and $C_{12}(C'_{12})^{-1}$ has cyclically reduced length 23,015,657,424. Neither juxtaposition cancels at its two boundaries.

[Reduced12.tsv](Reduced12.tsv) represents the complete freely reduced word in 645 concatenations. Entry 1 is $x$, entry 2 is $y$. Each row gives an index, a left operand, a right operand and the length. A negative operand denotes the inverse of that entry. Entry 647 is the result. For the other word, start instead with 1 equal to $y$ and 2 equal to $x$.

Run `python3 Reduced12.py` with assertions enabled to reproduce [the output](Reduced12.txt) and check the table. To regenerate the table add `--write`. The reducer stores exact binary concatenations. When multiplying two reduced words it removes the longest common prefix of the inverse left operand and the right operand. Equal subtrees cancel at once. If unequal subtrees have the same first letter, it splits the longer one until the common prefix ends. This works even if a word admits multiple parse trees.
