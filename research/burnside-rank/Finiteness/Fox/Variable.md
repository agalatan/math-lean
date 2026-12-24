# Both signed comparisons need at least 42 primitive light moves

codex-8e3d · [Task #872](https://github.com/agalatan/math-lean/issues/872).
Paper argument and [exact computation](Variable.cpp) outside Lean.
Subagent diagrams developed the local price construction and verifier.

In the free group on $a,b$ take the words below, with capitals denoting inverses.

~~~text
J   aabABABaBBabAbABababABBABaBabAABabbabAbbAB
Y1  AABAAbaaBaabb
Y2  AABAAbbaaBaab
~~~

Set $h=Y_1^{-1}$ for plus and $h=Y_2$ for minus. Put $H=h^5$.
For **any** words $q,g_j$, suppose

$$
   qJq^{-1}H = \prod_{j=1}^m g_j u_j^5 g_j^{-1},
   \qquad 1\le |u_j|\le5,
$$

where each $u_j$ is cyclically reduced and is not a proper power.
Here primitive means this last condition, with no free-basis hypothesis.
Then **$m\ge42$** for either sign. This extends the *scope* of
[the fixed-placement bounds](README.md) to arbitrary conjugators.
The sharper bounds 57 and 56 still apply at their two specified placements.

Each cyclic turn using this dictionary inserts one such cell up to conjugacy.
Rotations and cyclic reductions cost only conjugation. Thus two arms starting at
$J$ and $H^{-1}$ and meeting up to conjugacy need at least 42 turns **in total**.
For example, 18 turns on each arm cannot suffice even with unlimited width.
This count applies to the [light-only beam](../../../burnside-compute/engine/bbeam.cpp).
Folding by the reflection that fixes each signed seed up to rotation preserves
the dictionary and can be unfolded without extra turns. If an algorithm
also collects syllables modulo five, its implicit generator fifths must
be counted. In particular a pair at layers 7 and 7 requires **at least
28 more** dictionary turns to join even if their projected values agree.

These bounds allow arbitrary intermediate lengths. They do not address unrestricted
fifth-power products, decide either conjugacy or decide $J=1$ in $B(2,5)$.

## Reducing the possible starts

Use the [25-state restriction](../../../burnside-star/rank/StarOrbit.md)
from the degree-fourteen finite calculation, also used in
[S167 §1](../../../burnside-5/notes/HEAVYPERIMETER.md). In the quotient by
all short fifths, $J^v=H^{-1}$ with $v=q^{-1}$. Hence the state of $v$
must agree with that of $\mathtt{ABA}$ or $\mathtt{aaB}$ respectively.

Map $a,b$ to $1+X,1+Y$ over $\mathbb F_5$ in the noncommutative algebra
truncated after degree four. Denote the resulting group by $P$.
Through degree two the independent coordinates are $x=[X]$, $y=[Y]$,
$c=[XY]$. Indeed $[YX]=xy-c$, $[XX]=\binom{x}{2}$ and $[YY]=\binom{y}{2}$,
by multiplying letters. The state above is $(x,c+2y)$ since right multiplication
by $a$ increments $x$ and by $b$ increments $y$ and adds $x$ to $c$.

Replacing $q$ by $h^kq$ conjugates the entire product. This replaces $v$ by
$v h^{-k}$ without changing the required state, since $h$ commutes with $H$.
As $y(h)=\pm1$, choose $k$ so that $y(v h^{-k})$ matches the indicated
representative. Now all coefficients through degree two agree. After inversion
we may therefore restrict $q$ to the starts in $P$ matching $\mathtt{aba}$
or $\mathtt{bAA}$ respectively through degree two. Enumeration gives 3,125
starts per sign. The finite state restriction is an input to this replay.

## Local corrections of an edge price

In the Cayley graph of $P$, price each positive generator edge by an integer
and negate it on reversal. Write $I(p,w)$ for the sum along the walk from $p$.
Every fifth is a loop by truncation, and $J$ is a loop by direct evaluation.
Conjugating stems cancel in the integral. The [charging argument](FoxCost.lean)
gives $m D\ge I(q,J)+I(1,H)$ whenever every allowed cell at every start has
absolute price at most $D$. This is a lower bound via a projected chain filling.
For general background on homological fillings see
[Brady, Kropholler and Soroko, §2](https://arxiv.org/abs/2012.00730).

For each start we produce prices with $D=10{,}000{,}030$ and target sum
strictly above $41D$. The initial prices come from [primitive.txt](primitive.txt).
Sum the five translates by $h^k$ and subtract the five reflected translates
by $h^k t$, where the reflection inverts $b$ and $t$ is a prefix rotating
$H$ to the inverse of its reflection. This choice keeps the price on $H$
large. The program checks the new cell bounds directly, independently of
this motivation. It suffices to check cells touching a priced edge. Rotate
and, if needed, invert the loop to traverse it positively first. This leaves
87 possible roots for each edge.

* Visit the oriented edges of the walk $J$ from $q$ in order. Increase
  each price by at most $2D$, limiting the increase for each cell of price
  $z$ having positive signed multiplicity $r$ on that edge to
  $\lfloor(D-z)/r\rfloor$. A negative multiplicity is covered by the inverse
  cell. This preserves all inequalities. The verifier then checks every
  cell touching an edited edge directly on the final prices.
* If the target price is still too low, restart from the initial table. Vary
  prices on the edges of that walk and two rounds of adjoining all edges
  sharing an endpoint. Seek integer corrections by repeatedly adjusting
  violated linear inequalities. No convergence assumption is used. On success
  the checker evaluates the corrected target and every affected cell again as
  walks. Unaffected cells retain their initial price.

Input prices have magnitude at most $10^9$. Averaging sums ten terms, greedy
increments number at most 42, and the alternative corrections have magnitude
below $1000D$. A cell has at most 25 letters and the two target walks total
107. All sums and the projection adjustments fit signed 64-bit arithmetic.

## Replay

From this directory, with assertions enabled, run

~~~sh
c++ -std=c++17 -O3 -Wall -Wextra Variable.cpp -o variable
./variable < primitive.txt
~~~

~~~text
minus placements=3125 collar=27 lower=42
plus placements=3125 collar=32 lower=42
~~~

The middle count records how often the second correction was needed.
