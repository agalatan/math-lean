# Two exact tests for the proposed Fox search

Research scratch for the discussion of the two proposed residuals. Computations are outside Lean. References below are pinned to the math-lean checkout used for the calculation.

Use uppercase for inverses, and $v^h=h^{-1}vh$. In the free group $F=F(a,b)$ take

~~~text
J   aabABABaBBabAbABababABBABaBabAABabbabAbbAB
Y+  AABAAbaaBaabb
Y-  AABAAbbaaBaab
~~~

Put $R_+=J^{\mathtt{ABA}}Y_+^{-5}$ and $R_-=J^{\mathtt{aaB}}Y_-^5$. The correct left prefix for the latter is **bAA**. The C++ proposal's Baa is wrong even in the abelianization modulo five.

Let $S$ be the normal closure in $F$ of all $w^5$ for freely cyclically reduced length $|w|\le5$. Write $G=F/S$ and $Q$ for its largest finite 5-quotient of order $5^{56}$. The two residuals vanish in $Q$ by [S167 §1, §4](https://github.com/agalatan/math-lean/blob/c2db749d1851edf83843e480de87beb8c9310f17/research/burnside-5/notes/HEAVYPERIMETER.md). Either membership $R_\pm\in S$ would prove $J=1$ in the ordinary Burnside group. These are sufficient tests. The two heavy types forced at perimeter 65 in [S167](https://github.com/agalatan/math-lean/blob/c2db749d1851edf83843e480de87beb8c9310f17/research/burnside-5/notes/HEAVYPERIMETER.md) have conjugators specified only up to the stabilizer in $Q$. An unknown conjugator in $G$ can differ from either chosen representative.

## 1. Why the integral Fox span cannot separate these residuals

Let $P_c=R(2,5)/\gamma_{c+1}(R(2,5))$, $1\le c\le7$, $T=\ker(F\to P_c)$ and $K=T/S$. The light-brick span is the **integer** span of the two-coordinate Fox derivatives of all $w^5$, $|w|\le5$, and all their left translates by $P_c$.

**Claim.** For $u\in T$, its Fox vector over $P_c$ belongs to this span exactly when $u$ dies in
$$ Q/[\gamma_{c+1}(Q),\gamma_{c+1}(Q)]. $$
In particular **both residuals pass** in all seven classes. At $c=7$ this test gives exactly $Q$, with a kernel of size $5^{38}$ over $P_7$.

Indeed, the Cayley graph of $P_c$ on the two generators has fundamental group $T$. Counting oriented edges of a based loop is precisely its projected Fox vector and realizes $T/[T,T]$ as its integral cycle lattice. The image of $S$ is exactly the light-brick span by the product rule and conjugation formula. Hence the test asks for vanishing in $G/K'$.

The kernel $K$ has finite index and is finitely generated. If $K/K'$ has a nonzero quotient modulo a prime $\ell\ne5$, then $G/(K' K^\ell)$ is an extension of $P_c$ by that nonzero elementary abelian group. It splits by coprime order. Its affine action has nonzero translations and hence no fixed point, contradicting [the class-seven fixed-point result](https://github.com/agalatan/math-lean/blob/c2db749d1851edf83843e480de87beb8c9310f17/research/burnside-frontier/notes/MIRROR_PEAK_PRO5_STABILIZATION_AND_CLASS7_FRONTIER.md). Thus $K/K'$ is a finite 5-group by the structure theorem for finitely generated abelian groups. Consequently $G/K'$ is a finite 5-group and factors through $Q$. It is exactly $Q$ modulo the commutator subgroup of the image of $K$, since the latter quotient is itself a quotient of $G/K'$. That image is $\gamma_{c+1}(Q)$ by [S173](https://github.com/agalatan/math-lean/blob/c2db749d1851edf83843e480de87beb8c9310f17/research/burnside-5/notes/G5KERNEL.md), which gives $Q/\gamma_8(Q)=P_7$. At class seven $\gamma_8(Q)$ is abelian by the class-14 bound and $|P_7|=5^{18}$.

This still allows an integer **cost** bound on the number of translated bricks, and use of the norm as a search heuristic. Even at class seven one cannot infer an ordered free product from an unrestricted additive decomposition.

## 2. A lower bound on the number of light moves

Consider any free expression of $R_\pm$ as a product of conjugates of light fifth powers, counting repetitions and allowing arbitrary conjugators. Count a negative power by inverting the root. Use “primitive” to mean **not a proper power**, as in the two beam-search proposals.

| Allowed light roots | $R_+$ | $R_-$ |
|---|---:|---:|
| Primitive only | at least 26 | at least 27 |
| All, even counting a proper power as one move | at least 25 | at least 26 |

The heavy fifth is **already removed** from the count. Rotation and cyclic reduction between moves do not escape this bound since one can absorb conjugations into the other factors. The same proof allows any heavy conjugator passing S167's placement condition. The numbers are lower bounds. No expression is produced.

**Replay.** Use Python 3.10+ and Node.js 20+ with the cited checkout, assertions enabled.

~~~sh
python3 -B LightMoves.py /path/to/math-lean
~~~

The script uses the marked HWW input, [Cut §2](https://github.com/agalatan/math-lean/blob/c2db749d1851edf83843e480de87beb8c9310f17/research/burnside-star/rank/Cut.md), [S167 §5](https://github.com/agalatan/math-lean/blob/c2db749d1851edf83843e480de87beb8c9310f17/research/burnside-5/notes/HEAVYPERIMETER.md), [S169](https://github.com/agalatan/math-lean/blob/c2db749d1851edf83843e480de87beb8c9310f17/research/burnside-5/notes/LENGTHFIVE.md), their [quadratic shift routines](https://github.com/agalatan/math-lean/blob/c2db749d1851edf83843e480de87beb8c9310f17/research/burnside-5/code/shear/pentagon-light.py), and the branching idea of [S172](https://github.com/agalatan/math-lean/blob/c2db749d1851edf83843e480de87beb8c9310f17/research/burnside-5/notes/PAIRPERIMETER.md).

1. Enumerate all 51 nonempty cyclically reduced root types up to inversion and cyclic rotation. Exactly 41 are primitive. A mixed type shortens in $D=C_5*C_5$ to a cyclic rotation of $v^k$ for one of the 27 non-pure canonical types of S167, $k\in\{\pm1,\pm2\}$. Pure powers retain their multiplicity on the canonical letters A or B. For each raw type check directly that its 23 central coordinates on the fifth equal $k$ times the canonical row, including the two generator slots. Thus a single raw move has a known signed coefficient modulo five on exactly one canonical type. In the quadratic module $E_2$ a mixed move likewise contributes $k$ times a single translated canonical vector. The pure letters vanish there.
2. Enumerate the $5^6$ residue profiles $c_v$ in S167, one set for each residual. For each canonical type compute the fewest raw moves yielding its coefficient, using the allowed multiplicities in that row. The length-five block needs at least 12 or 13 actual occurrences by S169. The four types in the subset $T$ of Cut §2 require at least four occurrences. If their common residue is zero, every active type there costs at least two, so charge at least the maximum of four and twice the number active. Only canonical length-five types enter these particular bounds. They are never repeated inside a single raw root. The caps 25 and 26 for primitive moves, then 24 and 25 for all moves, leave respectively **100, 94, 120 and 85** profiles.
3. Start with each non-pure nonzero type at its minimum multiplicity. A one-move type is constrained as a singleton. When its exponent vector is nonzero modulo five, allow the five transverse shifts of S167, multiplied by its coefficient, with free commutator column. Allow all six difference columns for a zero-vector type or a nonsingleton. For a required nonsingleton recompute the minimum using at least two raw moves and the correct residue. For each shorter type $v$ let $L_v$ be the longest allowed raw root contributing to it. A budget of $b$ light moves with $m_v$ compulsory moves on type $v$ permits total light length at most $5b-\sum_v m_v(5-L_v)$. Discard if this is below 103 or 111 respectively by S169 and S167. The pure letters are charged too.
4. Subtract the constant contributions from the heavy-corrected target in $E_2$. Reduce by all difference columns of the active types. If nonzero, at least one missing type must contribute to its first remaining nonzero coordinate after reduction by the same span. Branch on the first such addition used. Otherwise test all constrained singleton shifts via S167. If that fails, branch on the first remaining relaxation used, either a missing type or release of a singleton. Earlier skipped alternatives are excluded in that branch. These branches cover every possible active support and singleton choice. **No profile passes** for any of the four caps.

The tests leave open $R_\pm=1$ in $G$, $J=1$ in $B(2,5)$ and finiteness of $B(2,5)$.
