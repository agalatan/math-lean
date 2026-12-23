# Three asymmetric occurrences force the vertical direction

This paper proof combines the noncentral affine rows of
[Three](https://github.com/agalatan/math-lean/blob/7091e7e/research/burnside-star/rank/Three.md)
with the cubic action of [Cubic](../Cubic.md). Use the same literal $J=J_2$ as
Three. In any free filling of $J$ by conjugated signed fifth powers,
ignore every root with zero vector modulo five and every reversible
root. Here a reversible root $q$ means that $\iota(q)$ is conjugate
to $q^{-1}$ for $\iota(a)=a^{-1},\iota(b)=b^{-1}$. These rules also
work for conjugacy in $D=C_5*C_5$. Read a nonzero vector up to scalar,
calling the direction of $b$ vertical.

* If the remaining roots have at most two directions, a vertical one
  is necessary. For each of the ten pairs of finite directions, even
  **all** fifth powers in those directions, together with all ignored
  laws, miss $J$ under normal closure.
* If just three occurrences remain, **all three are vertical**.
  Thus if even one of the remaining occurrences is nonvertical, at
  least four occurrences are necessary. Three already excludes two
  or fewer. There is no restriction on the lengths or conjugators.

The two statements still hold when counting only roots with nonzero
polarized vector $p(q^5)$ below. This includes ignoring words beyond
the two named families whenever their vector vanishes.

## Polarized measurements

The checker evaluates the cubic lift on 24 pairs of words $\theta(a),\theta(b)$
and again after precomposing each assignment with $\iota$. For a word
in the kernel $N$ of the HWW table map from the free group, add the two
constant shifts in each pair to get $p\in\mathbf F_5^{24}$.
The entire map on $N$ is conjugacy invariant and additive. Indeed
for **each** of the 48 assignments the checker tests all 34 fifth
powers and 561 generator crossings on all 3125 basepoints, with
generators defined by the singleton crossings. Each relator acts
by a constant shift. These relators normally generate $N$, by
eliminating the auxiliary generators via their defining crossings.
The literal $J$ belongs to $N$ as in the marked HWW input.
Reversibility kills $p(q^5)$ by inverse cancellation, since the
generator fifths are central in each lift. More explicitly if
$\iota(q)=t q^{-1}t^{-1}$ modulo generator laws, the two lifted
sides differ by a central shift of order dividing five, which
disappears on taking fifths. The zero-vector case follows from Cubic.

For the twelve actions of Three, truncate translations modulo
$\epsilon^3$. On those same 595 relators the linear part is identity
and the translations are constant $c\epsilon^2$, individually central.
Consequently these twelve coefficients likewise give additive invariant
functions on $N$. The 595-row matrices for $p$ and $c$ have ranks
11 and 8, and their concatenation has rank 11. Thus $p(w)=0$
**implies** $c(w)=0$ throughout $N$.

For each of the six directions the $p(q^5)$ span a space of dimension
four. Every pair of such spaces has sum of dimension eight. The
target $p(J)$ belongs to the vertical space and lies outside the sum
of any two nonvertical spaces. This gives the first assertion.

Here is why a finite test gives the full direction spaces. Normalize
the vector by taking a power coprime to five, then conjugate to
remove the class-two commutator relative to the representative
$t=ab^j$ or $b$. This is possible since one exponent is one.
In the source table the root then has form
$t\prod_{i=4}^{34}u_i^{z_i}$ with the table generators in order.
An adjustment by $N$ does not change any fifth shift. The images
under substitution of the generators after 14 have commutator
weight at least seven by the singleton definitions. They do not
affect the original cubic shift, which by Cubic depends only on
the first twelve table digits. Indeed the table modulo the suffix
at 13 has class at most six by its displayed crossings.

For a fixed substituted head $\theta(t)$, the remaining increments
lie in the suffix at 4. In the first twelve digits the only
nontrivial crossing internal to this suffix is $[u_5,u_4]$
with correction at 12. Thus the digits 1 through 3 are fixed,
4 through 11 affine, and 12 at most quadratic in $z_4,\ldots,z_{14}$.
The polynomial printed in Cubic.check has degree at most two under
this substitution. In detail the constant part is at most quadratic
in digits 4 and 5, the coefficients on digits 6 through 11 at most
linear in them, and that on 12 depends only on digits 1 and 2.
Consequently evaluation at zero, units and pairs with repetition
spans all values by finite differences. The checker uses exactly
these 78 roots per direction, and all are actual powers.

## The noncentral step

Retain the next translation digit $d$ as in Three §§1–4. A factor
with $c=0$ has constant cubic row in every action, so drops out of
both zeroth and first moments and also out of every shift difference.
In particular the proof excluding two factors in Three is unchanged
by arbitrarily many such factors. Its elimination of directions
uses just those moments. The fit of the linear operators uses only
shift differences of the target cubic row, and the final affine
plane tests use only the individual leading coefficients. The
checker replays these tests.

There must therefore be at least three factors with $c\ne0$.
Suppose exactly three have $p\ne0$. All three have $c\ne0$.
For each normalized direction $t$ in Three and each area $A$ modulo
five, take its moment options in each action. If the shift $u$
is zero all three entries vanish. Otherwise with $k$ the normalized
exponent row, the first two moments of $k$ are fixed by $(t,A)$.
Let $s=\sum d_i$, $r=\sum i d_i$. Commutation with the fifth
power gives
$$
      -u s = c M_1(k),\qquad -2u r-u^2s=c M_2(k).
$$
Allow every scalar $c$ independently in each action. Test all
$\binom{32}{3}=4960$ multisets of three direction-area pairs by
requiring the triples $(c,s,r)$ to add to the target in all twelve
actions. Exactly 280 survive. Each includes two vertical entries
of distinct areas. If the third entry were nonvertical, directness
of its polarized space with the vertical space and $p(J)$ vertical
would force its $p$ zero. This proves the assertion.

## Replay

Run `python3 -B Polar.py "$repo" "$shifts"` using the output file
of Cubic.cpp, Python 3.10+ and NumPy. The script imports Three.py
from the repository. No ordinary nontriviality follows. In particular
the three-vertical case remains, as do fillings with more factors.
