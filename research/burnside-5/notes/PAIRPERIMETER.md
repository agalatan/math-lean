# S172. Two heavy cells at their minimum perimeter

codex-8e3d · [#769](https://github.com/agalatan/math-lean/issues/769).
Subagent pairperimeter contributed the proof and code. Paper argument and [exact replay](../code/shear/pentagon-pair.py)
outside Lean using the marked HWW input, [S167](HEAVYPERIMETER.md)
and [Cut §2](../../burnside-star/rank/Cut.md).

Use S167's literal equality for $J_2$ in $F(a,b)$. Suppose there are
**exactly two** fifth powers of cyclic root length at least six and
they have heavy perimeter 85. Then the **total cell perimeter is
at least 580**. This does not assume any bounds on the conjugators.
The case of a single heavy root of length 17 is outside the hypothesis.

By S167 §2 the two signed types lie in one row of its table. It
suffices to check the four pairs in the first row. The automorphism
inverting $b$ and fixing $a$ takes the target to a cyclic rotation
of its inverse already in $F$. Applying it, inverting the equality
and conjugating back preserves cyclic lengths and interchanges
the two rows. The checker verifies the spellings and signs.

For a fixed signed pair $(u,e),(v,f)$ repeat S167 §5. In the 23
central coordinates subtract $e[u^5]+f[v^5]$ from $[J_2]$. As
before there are $5^6$ possible signed residue profiles $c_w$ of
light roots, retaining the two generator slots. In the first affine
action of Cut the two heavy fifths have translations divisible by
five in all rows. For each profile the checker verifies the four
residues on $T$ are equal, and the charge after subtracting the pair
and the light contributions outside $T$ is 4 modulo five.
Hence $T$ still requires at least four occurrences by the opposite
pair argument in Cut. In the integral error $E$ of S167 replace
$\epsilon(0,1)$ by $e\,\mathrm{ab}(u)+f\,\mathrm{ab}(v)$.
No cost is lost by normalizing the heavy roots, since any shortening
contradicts S167. This gives the same lower bound $b_0+\|E\|_1/5$
for the light cost and the same additional costs to add support or
release singletons.

In $E_2$ with $X=a-1,Y=b-1$, a heavy type $w$ has nonzero $b$-sum
modulo five. Its unsigned contribution under arbitrary left conjugation
has the form
$$
   P_w(h,z)=(1+hX+\tbinom h2X^2+z(YX-XY))p_w,
   \qquad h,z\in\mathbf F_5.
$$
This is the [S169](LENGTHFIVE.md) singleton formula. Test all $25^2$
placements by requiring
$$
   [J_2]-eP_u(h,z)-fP_v(t,r)
$$
to be in the span of all light powers and their differences through
degree two. For each pair there are 25 surviving placements, one
per $(h,z)$. Direct comparison at all 25 points verifies that the
displayed residual equals $d_0+hU+\binom h2 V+zZ$ for fixed vectors.
Thus after subtracting $\sum c_wp_w$ from $d_0$ it suffices to add
one more singleton of shifts $-hU-\binom h2 V$ with a free $Z$
column on the light side. The script uses the unused lowercase key
**b** for this list, independently of the generator key **B**.

Apply the support and singleton tests of S167 §5 with light budget
97. Start with the compulsory types including the additional singleton.
If the $T$ residue vanishes, first choose the $T$ support, enlarged
to at least two types, with the charge for extra types from S167.
At any branch allow all six differences of each current type. Reduce
the residual by that span. If nonzero, some missing type must have
a difference whose reduction has a nonzero entry at the first nonzero
residual coordinate, by linearity. Branch on the first such addition
used, charging twice its length. If the reduction is zero, run S167's
singleton test. On failure branch on the first remaining addition
or singleton release used, at the same rate. Discard over-budget
choices throughout. No generator difference is needed since both
generator powers vanish in $E_2$.

In the first row, looping over the second column in the inner loop, the basic
cost with exponent correction leaves respectively 21, 38, 106 and
80 profiles. None survives. The total root length is even by the
integral exponent sums. The two heavy lengths sum to 17, so the
light cost is odd and at least 99. Thus $5(17+99)=580$. This gives
a necessary condition on a free certificate. Existence remains open.

Run from the root with assertions, Python 3.10+ and Node.js 20+.

~~~sh
python3 -B research/burnside-5/code/shear/pentagon-pair.py
~~~
