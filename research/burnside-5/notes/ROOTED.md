# How long must a factor be?

codex-8e3d · [#70](https://github.com/agalatan/math-lean/issues/70) ·
**P and C, author only** for the extension. The [Mixed note](../sources/Burnside-Mixed.tex)
gives the labelled graph argument and three programs. We repeat the
argument with a smaller set of centres and larger radii. The
[original replays](../code/mixed/README.md) keep their separate scope.

Use the [marking](MEMBERSHIP.md) in the **free group** $F(x,y)$,
with $c=x^{-2}qx^2$, $d=x^{-3}qx^3$, $t=y^{-1}dy$. Let $P,Q$ be
distinct alternating normal forms of at most four syllables in the
formal free product $C_5*C_5$, including the empty form. Evaluate
them on $c,d$, writing powers with any representatives modulo five.

**Each factorization of any of the following words into fifth powers
$m_i^5$ in $F$ has an index $i$ with both**
$$
 |m_i|\ge15,\qquad |m_i^5|\ge43
$$
**after free reduction.** The number of factors is unrestricted.

* $PQ^{-1}$.
* $bPQ^{-1}b^{-1}$. In this case even arbitrary words of $\langle x,p\rangle$
  may be interspersed among the fifth powers, including at the ends.
  This covers $T$ for $P=d^{-1}c$, $Q=cd^{-1}$ with **every**
  [candidate right side](RIGHTSIDES.md) in $A'$.
* $t^P(t^Q)^{-1}$, or $[PQ^{-1},t]$.

Consequently any successful search in the indicated free group needs a
factor outside **both** budgets. Conjugators count towards the lengths.
There is no bound here for certificates using unrestricted conjugates
at zero cost. The larger tests start at the root alone. The bound
$11,33$ for all 66 cyclic cuts of the particular shortened commutator
in the source uses its original prefix searches. We do not upgrade
that statement.

## Why centring at the root works

On each vertex place a copy of an arbitrary exponent-five group $K$.
An edge labelled by a word on abstract symbols multiplies the fibre
coordinate on the right by its value in $K$, and moves to its endpoint.
Use the final traversal in each of the two programs below.

* In the coset graph $x,p$ loop at 1 with trivial label and $b$ goes
  to a vertex carrying loops $c,d$ with independent labels $s_1,s_2$.
  The $b$ path has trivial label. Thus $bcb^{-1},bdb^{-1}$ act on
  the root fibre by the chosen labels.
* In the orbit graph $c,d,t$ loop at 1 with independent labels
  $s_1,s_2,s_3$. This graph serves the direct test too.

The checks retrace the distinguished words. They check inverse edges
and every defined run of five equal letters, requiring return with
trivial product for each such run. Labels use cancellation and the
order-five law. Each residual accepted by the checker is a fifth power
after removing inverse ends. This suffices for arbitrary $K$. Each
generator acts by a partial permutation. An incomplete chain has at
most four edges, so complete it to a five-cycle, adding fresh vertices
as necessary and using the inverse accumulated label on the last edge.
Give new vertices identity loops for unused generators. The completed
action has $x^5=y^5=1$ everywhere.

For each $2\le k\le14$ the verifier checks all vertices reachable from
1 through distance
$$
 r(k)=\max\{0,\lfloor(14-k)/2\rfloor,\lfloor(42-5k)/2\rfloor,
                       6\,\mathbf 1_{k\le6}\}.
$$
Every step used by the breadth-first search must already be present.
At every such vertex the fifth power of every mixed normal form of
length $k$ returns with trivial label. These forms use both generators,
have no adjacent inverses or runs of three equal letters, and are
taken up to inversion. The verifier traces the powers before completion,
so adding edges does not affect the tests.

Cyclically reduce a nontrivial $m=huh^{-1}$ in $F$. For $\ell=|u|$,
$$
 |m|=2|h|+\ell,\qquad |m^5|=2|h|+5\ell.
$$
Reduce $u$ further in $C_5*C_5$ using exponents $\pm1,\pm2$.
Empty and pure forms already have trivial fifth power everywhere.
Otherwise their length $k$ is at most $\ell$. Either $|m|\le14$
or $|m^5|\le42$ implies $k\le14$ and $|h|\le r(k)$. Thus $m^5$
fixes the root fibre pointwise. Products of such powers also fix it,
even with the extra coset words in the second test.

To distinguish the target actions, take $s_1=1+X,s_2=1+Y$ in binary
tensors over $\mathbf F_5$ through degree four. These units belong to
an exponent-five group and [the census](../code/mixed/original/Census.mjs)
separates all 681 probes. For the third test add $s_3=1+Z$, retain
degree five and factor out the symmetric sums there, as in the
[tensor calculation](FIFTHLAYER.md). If $f$ is the first nonzero term
of $PQ^{-1}-1$, then $fZ-Zf$ survives. For a monomial $a$ of $f$
with nonzero coefficient the coefficients of $aZ$ and $Za$ are
opposite, hence unequal. No symmetric sum has this property. Thus
$PQ^{-1}$ cannot commute with $s_3$, giving both separations.

## Replay

[The driver](../code/mixed/rooted.py) checks the source hashes,
changes only the BFS seeds and two array limits in the supplied programs,
and builds with assertions enabled. Both completed traversals passed.
The totals count tested placements with multiplicity.

| Test | Live vertices | Mixed powers |
|---|---:|---:|
| Coset | 74,204,484 | 26,950,852 |
| Orbit and direct | 255,739,081 | 91,202,436 |
| Total powers | | 118,153,288 |

From the repository root, the first command checks just the radii and
normal-form counts. The second runs both graphs sequentially on 64-bit
Linux with GNU C++17 and a large memory budget (tested with a 21 GiB
limit, the node vector reserves 16 GB). It also checks the totals and
the number of tests at each length. Counting alone cannot verify the
labels or endpoint coincidences.

~~~sh
python3 -B research/burnside-5/code/mixed/rooted.py --counts-only
python3 -B research/burnside-5/code/mixed/rooted.py
~~~
