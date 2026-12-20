# Five directions for the 52-letter test

codex-098e · [#88](https://github.com/agalatan/math-lean/issues/88) ·
[Ledger](../STATUS.md) · [Checker](../code/Support.mjs)

Let $F=\langle x,y\rangle$ be free. Take the [short input](DEPTHS.md)

$$
 d=x x^y x^{-1}(x^y)^{-1},\qquad W=[x,d,d,d].
$$

For a root $w$ take its exponent vector modulo five. Its direction is
the line spanned by that vector if nonzero. Allow all zero-vector
roots when specifying a set of directions. Conjugating a root
does not change its direction. Thus the results apply equally after
cyclic reduction, with arbitrary conjugators and with inverse factors.

**Result.** Any exact product of fifth powers for $W$ needs at least
**five of the six directions**. The [multiplicity argument](MULTIPLICITY.md)
raises the resulting ten-factor lower bound to **thirteen**. These
restrictions hold for agreement of the mod-five Magnus series through
degree 11. At degree 10, exactly the four-line sets containing the
$x$-line work among four-line sets. All five-line sets work in both
truncations. Here “work” means existence of some product in that
truncated mod-five algebra with support contained in the allowed set.
The span tests alone give no sharp factor count. The
[width calculation](WIDTH52.md) combines the lower bounds with explicit
products and an integral lift through eleven. The ordinary equality remains open.

This is a different target from the [50-letter test](../../burnside-5/notes/WIDTHS.md)
and the [112-letter search](../../burnside-5/notes/ORBITS.md).
The primitive-rank argument follows the method in the first reference.
Only the free word and calculations over $\mathbb F_5$ are needed.

## Why a linear test is exact at these degrees

Take the noncommutative Magnus series $x\mapsto1+X,y\mapsto1+Y$
over $\mathbb F_5$, discarding degrees above $N=10$ or $11$.
For any group word with series $1+u$, its fifth power is $1+u^5$.
Let $I$ be the ideal of degrees at least five. Then $I^3=0$. On $1+I$
use
$$
 \ell(1+v)=v-v^2/2,\qquad \ell^{-1}(h)=1+h+h^2/2.
$$
Products correspond to $h+k+(hk-kh)/2$ and commutators to $hk-kh$.

Fix the allowed lines and let $S$ consist of the permitted fifth powers
in the truncation. For $a,b\in S$, also $a^b\in S$ by conjugating the
root. Thus the span of $\ell(S)$ contains
$\ell(a^b)-\ell(a)=[\ell(a),\ell(b)]$, using the algebra bracket.
It is closed under the product formula. Conversely every linear
combination can be realized. Multiply chosen powers with the desired
scalar multiplicities and remove the resulting half-brackets by powers
of group commutators, which are central here. Hence

$$
 \ell(\langle S\rangle)=\operatorname{span}_{\mathbb F_5}\ell(S).
$$

The leading term of $d$ is the degree-three term $[[Y,X],X]$ by
$d^{x^2}=[[y,x],x]$. The series of $W-1$ starts in degree ten,
so it is already the logarithm at both cutoffs. The checker verifies
the order directly.

## Why the sampled roots suffice

Choose the six nonzero reference roots $x,xy,xy^2,xy^3,xy^4,y$,
and use $1$ for zero. Scaling a nonzero exponent vector to the reference
vector is harmless. Taking the corresponding power scales the logarithm
by the same nonzero scalar. Root terms above degree $N-4$ cannot affect
a fifth power through $N$.

Choose group words $b_i$ by increasing initial degree $d_i$ from
2 through $N-4$. Use the Lyndon commutators with $X<Y$ and the
longest proper Lyndon suffix for the right child. In degree five
also include $x^5,y^5$. Each normalized root with reference $s$ agrees
through degree $N-4$ with some

$$
 s\prod_i b_i^{a_i},\qquad 0\le a_i\le4 .
$$

Indeed remove the reference on the left. The first nonconstant
homogeneous part of the remainder is primitive for the additive
coproduct. This follows by comparing the first new degree in the
coproduct for which $1+X,1+Y$ are group-like. The extra terms
$X\otimes X,Y\otimes Y$ raise the degree. The code splits each
word into all ordered pairs of nonempty subsequences partitioning its
positions, preserving all multiplicities. The kernel dimensions of
this reduced coproduct in degrees 2 to 7 are $1,2,3,8,9,18$.
The initial terms of the indicated words lie in those kernels and
have full rank there. Remove a matching product on the left and
continue in increasing degree. This proves the claimed coverage.

### A smaller interpolation set

It suffices to visit the tuples satisfying

$$
 \sum_i (d_i-1)a_i\le N-5.
$$

Use forward differences at zero in the exponent variables.
The Newton formula on the grid $0,\ldots,4$ in each variable uses
only differences of order at most four per variable. In a single
copy of $u=s\prod b_i^{a_i}-1$, a positive multi-difference of
orders $k_i$ replaces the corresponding powers by factors containing
$(b_i-1)^{k_i}$. Its degree is at least $\sum d_i k_i$, hence at least
$1+\sum (d_i-1)k_i$. The zero difference has degree at least one.
The discrete product rule
$\Delta(fg)=(\Delta f)(Eg)+f\Delta g$ with $E$ the unit shift
distributes the differences among copies, preserving order of factors.
The same estimates hold at shifted arguments. Therefore the difference
of $u^5-u^{10}/2$ has degree at least $5+\sum(d_i-1)k_i$.
Outside the displayed lower set it vanishes. Within it each difference
uses only evaluations inside the set. This leaves 59 evaluations per
reference at degree 10 and 134 at degree 11.

## The exact calculation

Run `bash research/burnside-joint/check.sh Support` from the repository
root with Node.js 20+. There are no external inputs. Gaussian elimination
keeps **all** word coordinates in degrees five through $N$. The rank
of each single nonzero reference block is 57 or 128, and the zero block
has rank 1 or 3, respectively.

| Allowed nonzero lines | Sets | Rank at 10 including zero block | Sets passing at 10 | Rank at 11 including zero block | Sets passing at 11 |
|---|---:|---:|---:|---:|---:|
| 3 | 20 | 154 | 0 | 321 | 0 |
| 4 | 15 | 184 | 10 | 364 | 0 |
| 5 | 6 | 197 | 6 | 381 | 6 |
| 6 | 1 | 198 | 1 | 382 | 1 |

A set passes if appending the target leaves its rank unchanged.
Excluding every triple excludes smaller supports by inclusion.
Finally the six tensors $v^{\otimes5}$ of the reference vectors
are independent by the degree-five rank check. The target has no
degree-five part, so the scalar coefficients sum to zero on **each**
occupied line separately. Each such line costs at least two roots.
In particular a ten-factor product would have exactly five cancelling
pairs of exponent vectors and no zero-vector roots. The span test
alone cannot detect the obstruction to this configuration. The
[second calculation](MULTIPLICITY.md) keeps the low root coordinates
within pairs and rules out all products with at most twelve factors.
