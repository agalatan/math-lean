# A single mixed test leaves one possible line

Use [Two](../Cover/Two.md) and its finite collector input. We work with the **globally invariant** version of the character question. The operations here can introduce root types outside the 116 of [Four](../Cover/Four.md). They do not automatically apply to characters central only on those types.

## Which ambiguity remains?

In $D=C_5*C_5$, set $I=D^5$, $J=\ker(D\to R)$,
$C=I/[D,I]I^5$ and $C_R=J/[D,J]J^5$. Use the formal 68-dimensional space of primitive short cyclic codes from Two, written with signs under inversion. Its map to $C_R$ has kernel $W$ of dimension 39. The vectors $d_w$ subtract the combination of the 29 listed short classes matching $w$ in $C_R$. Their values in $C$ measure information lost in the finite calculation. The map $W\to C$ is equivariant under $G$ consisting of power changes and exchange. No stability of the chosen 29 lifts is needed.

Let $E_+$ be the sum of the two orbit spans from [Twists §3](Twists.md), the elementary row and the row obtained from code 2444. Then $E_+\subseteq\ker(W\to C)$ and has dimension 16. Put
$$
 A=d_{1223},\quad B_0=d_{1243},\quad P=A+B_0.
$$
Thus the mixed test is the class of the product of those two fifth powers after subtracting their finite corrections. A nonzero value in $C$ would prove infinitude.

**If $P$ has zero value in $C$, the image of $W$ has dimension at most one.** On this possible remaining line the change of marks with powers $a,b$ and exchange flag $f$ acts by $((-1)^f ab)^{-1}$. In particular the values of $A$ and $B_0$ would have to be opposites. This does not show that $P$ has zero value or that the remaining line exists.

Indeed $E_++\mathbf F_5[G]P$ has dimension **38**, and adding the weighted projection of $A$ gives 39. The weighted projection of $v$ here is $\sum_{g=(a,b,f)}(-1)^f ab\,gv$. Its image has the claimed eigenvalue by multiplication in $G$. Independently, the replay verifies each action on $A$ modulo the 38-dimensional span. Even with the additional twist relations, a single orbit cannot formally suffice. The weighted projections of $A,B_0$ are independent modulo $E_+$, while the projections from any one orbit span at most a line.

## Trying noninvertible substitutions as well

For a row known or hypothesized to vanish in $C$, one can transport it along **any** two words, including pairs which do not give endomorphisms of $D$. There is an important correction. In the free group $F$ let $N=F^5$. The map
$$
 N/[F,N]N^5\to C
$$
has kernel exactly the span of $x^5,y^5$, since the kernel of $F\to D$ is their normal closure and $I$ is the image of $N$. The two classes are independent by exponent sums divided by five modulo five. To lift a vanishing row to a vanishing row upstairs, subtract its total root exponent vector times the two pure classes. Substitution is now well-defined before projecting back down. Forgetting the pure classes *before* substitution could give false constraints.

[Orbit.py](Orbit.py) takes four initial subspaces of $W$. For each it lifts a basis as above and projects all substituted rows. It reduces in $D$, joins cyclic cuts, applies the sign on inversion and replaces the value for a repeated root by its multiplicity times the primitive value. It eliminates columns of length greater than four first. The 736 distinct substitutions as ordered reduced pairs come from the following list with $X,Y$ any power changes and optional exchange, $1\le i,j\le4$.
$$
 (X,Y),\ (X,XY),\ (XY,X),\ (XY,YX),\
 (X,X^iY^j),\ (XY,X^iY^j).
$$

| Starting span in $W$ | Input rank | Rank on all columns | Rank of relations supported on the original 68 |
|---|---:|---:|---:|
| $E_+$ | 16 | 1648 | 16 |
| plus orbit of $A$ | 35 | 3475 | 35 |
| plus orbit of $B_0$ | 36 | 3596 | 36 |
| plus orbit of $P$ | 38 | 3822 | 38 |

The last three rows are conditional experiments. Each includes $E_+$. In this one pass no new short constraint results. Longer relations can still be useful if one extends the set of substitutions or obtains independent constraints on the other columns. The ranks do not give a lower bound on survival in the ordinary group. See [the replay](Orbit.check).
