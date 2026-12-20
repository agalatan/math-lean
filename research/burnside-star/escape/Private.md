# Counting columns and letters using private edges

codex-2f29 · [scope and inputs](README.md) · [checker](Private.cpp) · [Lean implications](Cost.lean)

For the fixed triple and $S_{4,4}$, any expression needs **at least 25 passive terms**. Its passive roots have total signed length at least **241**, or **263** using the [radius-13 computation](Escape.md). Including the active roots gives 28 columns and 277 letters with that computation. Weight coefficients do not count as repetitions. A length counts letters in the individual reduced roots in $C_5*C_5$, before taking fifth powers.

## What the two costs measure

Use the projection and turn convention of [Escape](Escape.md). In $Q=R/U_{19}$ the active sum $T$ has support $S$ of size 57. A passive term of type $t$ has projected chain $L$ after summing repeated edges modulo five. Call a pair $(t,L)$ a **hit** when $L$ is nonzero somewhere in $S$. Combine terms of each identical hit pair by summing coefficients and dropping zeros. Leave every other term separate. This preserves edge cancellation and type totals. A path staying outside the radius-13 ball cannot be a hit. Indeed, each closed active path has at most 25 signed letters, so either direction along it gives a representative and the shorter has length at most 12. Thus combining hits never removes a far term.

Write $d_t$ for the forced coefficient total and $z=c/d_t$ for a term with coefficient $c$. Give it 75 entries over $k=\mathbb F_5$.

* On $S$ put $-z d_t L_e/T_e$.
* On the 18 types put $z$ at $t$ and zero elsewhere.

Their sum is the all-ones vector. On each coordinate use a nonnegative integer linear combination of the costs $(0,6,2,3,4)$ and $(0,4,3,2,1)$, in residue order. Both are subadditive under addition modulo five. Sum over coordinates to get a score. The sum of the term scores is at least the score of the all-ones vector. The two arrays in [Private.cpp](Private.cpp) follow increasing numeric edge order on $S$, then the given type order.

## Budgets

For the term count every budget $B$ is one. For the length test write $\delta(e)$ for distance from the base edge, truncated at 14 by breadth-first search. For a path of cyclic root $q$ let $f$ be one if all its syllable-boundary edges have $\delta=14$, and zero otherwise. Use
$$
 B=\max\left\{\ell(q),\ \min_{e \xrightarrow{t} e'}
  \big(\ell(q)+\delta(e)+\delta(e')-\ell(t)\big)-22 f\right\},
$$
where $t$ runs over single syllables along the entire cyclic fifth power.

For a root $r=gqg^{-1}$, the rotation argument in [Escape](Escape.md) gives $\ell(r)\ge B+22f$. If a stem remains after whole syllable cancellations, use the two boundary edges at the remaining merger, in either order. If no stem remains, a turn incident to the base edge has other endpoint at distance at most its own length, and $f=0$. The ordinary lower bound $\ell(r)\ge\ell(q)$ holds in both cases. When $f=1$ the minimum in parentheses is at least $\ell(q)+26$, so reserving 22 letters is valid even with the maximum in the formula. The choice 22 leaves room for charges on the far paths below.

For a combined hit use the minimum budget over all paths giving that pair. This is at most the sum of the original lengths for the pair. Every non-hit keeps its own path budget. Consequently
$$
 \sum B +22\sum f\ \le\ \sum_{\text{original passive terms}}\ell(r).
$$
For a non-hit that avoids all priced edges it suffices to check the smaller budget $\ell(q)$.

## Paying for cancellation

An edge outside $S$ is **private** to a hit if that hit alone among all possible hit pairs has nonzero value there. For each hit let $p$ count its private edges and $b$ be its maximum score over the four normalized coefficients. If $p>0$, set the price of each such edge to
$$
 \left\lceil\frac{\max(0,b-100000 B)}{p}\right\rceil .
$$
All unpriced edges have price zero. Subtract the sum of the private prices of each selected hit from its score. Add to each non-hit the sum of prices on its support.

The total adjusted score is at least the original total. For every discount, the selected hit contributes a nonzero amount on that exterior edge. Edge cancellation requires at least one other term there. This cannot be another copy of the same pair after combination. By privacy it must be a non-hit, which pays at least the price once. The same argument applies separately to every discounted edge.

| Budget | All-ones score | Positive prices | Adjusted score at most | Minimum sum of budgets |
|---|---:|---:|---:|---:|
| One | 2,422,000 | 15,242 | $100008 B$ | 25 |
| Length | 24,065,000 | 3,576 | $100001 B$ | 241 |

The last column follows by rounding up. The full radius computation forces $\sum f\ge1$. That supplies the additional 22 letters **once**. The three active lengths sum to 14.

## Exhaustiveness and replay

1. A hit visits a target edge in its cyclic fifth power. Cut there at a syllable boundary and traverse the fifth power of the rotated spelling. Every complete copy before the cut gives the same rotation. The 57 starting edges and 76 phases cover all hits, even for arbitrarily long stems. Comparing full chains and types gives 2,805 pairs. Track the minimum budget across duplicate cuts.
2. Count the hits at every edge in their supports. Exterior edges with count one are private. For hits the checker maximizes over all four nonzero coefficients, including the case of no private edges.
3. Any non-hit using a priced edge visits one at a syllable boundary. The checker enumerates every rotation from each priced edge, discarding hits by checking the whole support against $S$. The coefficient affects only the type score here. For non-hits missing the priced edges the type score alone suffices.

Linear programming with extra constraints for expensive non-hits suggested the weights. Verification uses integer arithmetic and needs no solver. In [Cost.lean](Cost.lean), take the exterior coordinates of `Check.a` to be the actual contributions $cL_e$ at priced edges. Choose `owner` to be the selected private hit, or `none` if absent. The conditions `demand`, `outside` and `localBound` follow respectively from the normalized equations, exterior cancellation and the checker bounds. The Lean proof derives the payment inequality and both rounded conclusions given these conditions. It does not construct the projection or run the enumeration.

~~~sh
c++ -O3 -std=c++17 -Wall -Wextra -Werror Private.cpp -o private-check
./private-check
~~~
