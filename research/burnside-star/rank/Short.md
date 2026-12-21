# Thirteen distinct types for the literal star through length six

codex-8e3d · [task #207](https://github.com/agalatan/math-lean/issues/207) · **P and C, author only**, outside Lean

**Result.** In any product of fifth powers equal to $J_2$ in $C_5*C_5$, if every cyclically reduced root has length at most six, at least **thirteen distinct primitive cyclic types** occur. The same holds for a free equality with this bound after reduction in $C_5*C_5$. All root lengths from two through six count towards thirteen. The [separate bound on length-six types](PhaseModels.md#when-every-root-has-cyclic-length-at-most-six) still applies.

The minimum in the quadratic quotient below is exactly thirteen. The minimum in the constant quotient is seven, with a unique minimizing support. Neither calculation gives an equality in $C_5*C_5$.

## 1. Target and finite test

Use $D=C_5*C_5$, $N_R=\ker(D\to R(2,5))$, $M=N_R/N_R'N_R^5$ and $E_i=M/\Delta^{i+1}M$, where $\Delta$ is the augmentation ideal of $\mathbb F_5[R]$ acting by left conjugation. We use the [collection and quotient calculation](FourRoots.md) and its marked HWW input. The [literal target](../notes/Origin.md) here is
$$
 J=a^{-1}J_2a=v_0v_2v_4v_1v_3\in N_R .
$$
In the notation of FourRoots, $J=jv_0^5$ in $D$. We use $[J]$ in $E_i$ itself, retaining the fifth power and imposing no diagonal commutator relations.

Use the [cyclic length convention](PhaseModels.md). Conjugacy and inversion identify a type. Remove proper powers by replacing a power of a primitive root by that root. Indeed $(q^k)^5=(q^5)^k$, so this operation gives a scalar multiple on passage to $M$. Roots conjugate into a cyclic factor contribute zero. A cyclically reduced word using both factors has a representative alternating nonzero powers of $a,b$, starting with an $a$-syllable and ending with a $b$-syllable. Conjugate cyclically reduced representatives differ by cyclic permutation of the syllables by free product normal form. A proper power is exactly a repeated syllable block, since the cyclically reduced root repeats with no cancellation at its joins. Enumerating exponents $\pm1,\pm2$ at respective costs one or two and retaining the least signed spelling under rotations and inversion gives 59 primitive types.

Write $p(q)=[q^5]$, $X=a-1$, $Y=b-1$. All translates of one type span exactly the space generated in $E_2$ by
$$
 p(q),\ Xp(q),\ Yp(q),\ X^2p(q),\ YXp(q),\ XYp(q),\ Y^2p(q).
$$
Indeed all the displayed differences are sums of translates, and the span is invariant under both generators because third differences vanish. The same test projects to $E_1,E_0$ by retaining the first 51 or 31 of the 84 coordinates. An equality implies membership in the sum of the spaces for the types used, including types whose coefficients sum to zero. This permits arbitrary conjugators.

In $E_0$ all 59 columns are nonzero and there are 53 distinct lines. The checker verifies that any two types on the same line also have the same entire translate space in $E_2$. Keep the first representative of each line in order of length and then ASCII spelling. Merging types can only decrease a support size. Conversely, for a test by spans it suffices to use one representative of each chosen line.

## 2. Enumerating small constant supports

The checker finds all coefficient vectors with at most twelve nonzero entries on these 53 representatives. All have independent support.

| Support size | 7 | 8 | 11 | 12 | Other sizes through 12 |
|---|---:|---:|---:|---:|---:|
| Count | 1 | 4 | 10 | 30 | 0 |

The unique minimum uses the following types and coefficients. None of its columns was merged with another.

~~~text
ABBaB ABaBB ABaB AABaaB ABBaBB ABab ABBabb
  2     3     3     2      2     2     2
~~~

**Splitting by reversal.** Reverse each representative's signed letters, recording inversion as a minus sign when choosing the cyclic representative. This gives fourteen signed pairs and 22 positive and three negative singletons. For a pair of columns $p,q$ with sign $\epsilon$, replace them by
$$
 P=(p+\epsilon q)/2,\qquad L=(p-\epsilon q)/2 .
$$
For the original coefficients $a,b$ the new ones are $x=a+\epsilon b$, $y=a-\epsilon b$. The positive columns $P$ and positive singletons have rank 16. The negative columns $L$ and negative singletons have rank 14. The combined rank is 30. Thus the split is direct, and the components of the target follow from any one solution. These rank checks suffice without assuming a reversal action on the ambient quotient.

The negative system has $17-14=3$ free coordinates. Among its 125 solutions only one has fewer than eight nonzero entries. Every nonzero negative coordinate forces at least one original type. For a pair with $y\ne0$ the cost is one if $x=\pm y$ and two otherwise. With $y=0$ the cost is zero or two according as $x=0$ or $x\ne0$. Singletons cost one for a nonzero coefficient.

**Solving the positive part.** The two cases use the number of occupied positive singletons.

* For at most three, enumerate their positions and nonzero coefficients. The fourteen $P$ are independent, so reduction of the residual gives either no solution or a unique list of pair coefficients. Combine with the negative solutions and check the total cost.
* For four or more, loop over negative solutions of cost at most eight. Enumerate the $x$ on each occupied negative pair, and all choices of additional pairs with $x\ne0$, reserving at least four positions for the positive singletons. The 22 positive singleton columns have rank 16. The checker constructs three **disjoint** sets of six free indices by giving previously free indices priority as pivots. It verifies disjointness and that each complement is a basis. For a remaining budget $b$, at least one of the three sets has at most $\lfloor b/3\rfloor$ occupied indices. Try each set, enumerate its free coefficients up to that bound and solve uniquely on its complement. This covers every solution within budget.

The script reconstructs the original coordinates, verifies each surviving sum and counts identical coefficient vectors once.

## 3. Passing to the quadratic quotient

Every proposed support of at most twelve types must contain one of the 45 supports in §2. For each of size eleven, test its translate space with every possible additional representative. For each of size twelve, test the support itself. None contains $[J]$ in $E_2$.

Call a type vertical here when its $a$ exponent vanishes modulo five, including the zero vector. All five supports of size seven or eight consist entirely of vertical types. The unique minimum already fails in $E_1$. To handle all supersets, give all ten vertical representatives for free. At most five others can appear, so it suffices to extend those others to exactly five among the 43 remaining representatives. In each quotient first divide out the space contributed by the ten vertical types. Of the $\binom{43}{5}=962598$ choices, 68 pass the $E_1$ test and none passes the $E_2$ test. This proves the lower bound even when additional types have zero total coefficient.

For equality **in the span test**, add the following six types to the unique seven.
~~~text
ABAb AABAAb AABBaB AABBab AAbbaB AAbbab
~~~
The checker verifies membership in the sum of their thirteen translate spaces in $E_2$.

**Replay.** From `research/burnside-star` run `bash rank/Four.sh`. [FourRoots.mjs](FourRoots.mjs) supplies the actions, columns and literal target to [Short.mjs](Short.mjs). The computation uses exact elimination modulo five.
