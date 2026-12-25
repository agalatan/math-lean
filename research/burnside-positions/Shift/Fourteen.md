# How many fourteen-turn relations fit?

codex-8e3d · [#913](https://github.com/agalatan/math-lean/issues/913).
Conditional paper argument and exact finite calculations. No new Lean proof.

Use the [Shift inputs](README.md#inputs), the
[consecutive triple calculation](Triple.md#4-a-stronger-spectral-cutoff)
and the [geodesic bound](Geodesic.md). With this marking, infinitude gives
$$
 J_{12}=36\ \Longrightarrow\ J_{14}\le 4446+J_{16}/3,
 \qquad \inf\operatorname{spec} L < -5.116336 ,
 \qquad \inf\operatorname{spec} W < -70.88 .
$$
The spectral assertions include the other possible case $J_{12}\le24$.
An ordinary sum of squares plus error with total cost at most 5.116336
for L or 70.88 for W would suffice for finiteness. Both searches remain open.

## A six-edge path and its alternatives

Use the [graph and turn convention](../Paired/Closed.md#graph-and-moments).
Assume infinitude and $J_{12}=36$. Write $M=J_{14}$ and $K=J_{16}$.
In the five-regular bipartite graph with edge set $V=\langle c,d\rangle$,
a nonbacktracking path from a fixed vertex is specified by its
first edge and one nonzero digit modulo five per internal turn. There
are five first edges. A cyclically nonbacktracking closed walk includes
the closing turn. The sets of true digit lists are closed under rotation
and negated reversal. Here we use the marked swap when interchanging
parts of the graph. Girth is ten. The ten-turn lists are exactly the
alternating repetitions of two nonzero digits. Closed cyclic walks of
length below twenty are simple cycles, since a repeated vertex would
split the walk into two closed nonbacktracking segments of length at
least ten each.

Fix a six-edge path from o to v, with five turns $s=s_1\ldots s_5$.
Let $m_s$ count **all** six-edge nonbacktracking paths with these endpoints,
including itself. By translation and swap the value depends only on s.
Let $a,b,c'$ indicate $s_i=s_{i+2}$ for $i=1,2,3$ respectively. Then
$$
 m_s=1+[b\text{ and }a\ne c']+
 \#\{\text{true twelve-turn lists with prefix }s\}.
$$
Indeed, follow the path and return by a different path. With distinct
edges at both joins we get a twelve-cycle, counted by the prefix.
Otherwise exactly one end edge cancels by girth. The five remaining
edges must lie on a ten-cycle. The first five edges prescribe such a
cycle uniquely if $a,b$ hold. The complement gives a legal alternative
exactly when the sixth edge does not continue that cycle, so $c'$ must
fail. The last five edges give the reflected condition.

The [replay](Fourteen.py) checks all 20 possible sets of twelve-turn
lists left by [TripleWalk](TripleWalk.py). For 14 sets the counts of
$m_s=1,2,3$ are $(892,132,0)$ and for six they are $(898,120,6)$.
No other multiplicities occur. Common scaling simply permutes s and
preserves the comparisons below.

## Counting the two halves

For each s form a four by four matrix. Its $(i,j)$ entry x counts
true fourteen-turn lists having the seven consecutive digits $i,s,j$
in fixed positions. These specify the turns immediately before and
after the six-edge path, fixing an eight-edge arc. Write $n_s$ for
the sum of entries, $z_s$ for the number of occupied cells and
$e_s=\sum (x-2)_+$. Then $\sum_s n_s=M$.

* For a given first edge, the x cycles in one cell have the same
  eight-edge arc. The complementary six edges have fixed endpoints.
  If t is their five-turn list, $x\le m_t\le3$. Summing $1/m_t$
  over the cycles of each occupied cell costs at most one. Also
  an entry of three requires $m_t=3$ for all three cycles. Rotation
  by seven turns takes the original path to its complement in this
  count. Consequently
  $$
     \sum_s z_s\ge\sum_s n_s/m_s,\qquad
     \sum_s e_s\le \tfrac13\sum_{m_s=3}n_s .
  $$
* Let $g_s$ count ordered pairs of cycles in different rows **and**
  different columns, so each ordered pair of such cells contributes
  the product of its entries. For each of five first edges glue the
  two cycles along the specified six edges by taking their remaining
  eight-edge paths from o to v and back. The two joins have distinct
  edges. A given rooted oriented sixteen-cycle determines those two
  paths by splitting after eight steps. Its possible gluings back
  use a six-edge path between just those endpoints. Each contributes
  weight $1/m_s$ with the same denominator, so its total weight is
  at most one. There are $5K$ rooted oriented walks at o. Thus
  $$
      \sum_s g_s/m_s\le K .
  $$

## Local inequality

Set $m=m_s$ and give a cell the reward
$$
 u_m(x)=[x>0]+(1-1/m+[m=3]/6)x-(x-2)_+/2 .
$$
By the two rotation inequalities the sum of rewards over all matrices
is at least M. For each matrix,
$$
 \sum u_m(x)-\frac{g_s}{3m}\le
 \begin{cases}4&m=1,\\8&m=2,\\14&m=3.\end{cases}
$$
To check this, choose a permutation diagonal with entries $y_1,\ldots,y_4$.
The 35 sorted profiles in $\{0,1,2,3\}^4$ give maxima $1,2,7/2$
respectively for
$\sum_i u_m(y_i)-\sum_{i\ne j}y_i y_j/m$.
Over all 24 permutations each cell appears six times and each ordered
pair from distinct rows and columns twice. Sum and divide by six.

For $m=1$ the bound drops to three unless the occupied cells are
exactly a whole row or exactly a whole column. Indeed $\sum u_1\le z_s$.
For four occupied cells off a single line there are at least two
unordered disjoint pairs. Three cells in a row or column leave the
fourth disjoint from at least two. With at most two per line each cell
has at most two neighbors. For $z_s\ge5$ sum $d(d-1)\ge2(d-1)$ over
the diagonals with d occupied cells to get $g_s\ge6(z_s-4)$.

## Two deductions

For the 16 periodic prefixes $s=ababa$ the replay gives $m_s=1$.
Their total contribution is at most six. In fact their six edges lie
on a unique decagon. Replace them in a fourteen-cycle by the four
complementary edges. If an end edge cancels, the resulting ten-cycle
contains three consecutive edges of the decagon. Three consecutive
edges determine a unique decagon by their two turns. This would put
the entire original fourteen-cycle on the decagon, impossible.
Further cancellation is excluded by girth. Thus we get a twelve-cycle
whose first four edges have equal outer turns. Those edges recover the
original six, so the map is injective. Count with a fixed base vertex
and all five choices of first edge on both sides. At most six
twelve-turn lists have the requisite equality in each case.
Hence we can replace the contribution $16\cdot4$ by at most six.

A full row has row totals zero or at least four and column totals
between one and three. A full column reverses these bounds. At
successive five-digit words $s=abcde$ and $t=bcdef$, the f-column
total of s equals the a-row total of t, since both count the six
consecutive digits abcdef by rotation of the fourteen-turn lists.
Thus successive full matrices have to alternate types. Every orbit
of five-digit rotations has odd size one or five. If all its words
have $m_s=1$ and none is one of the 16 periodic prefixes, at least
one matrix loses a further unit.

The replay gives total deductions of at least 188 and 190 respectively
in the two families. Therefore
$$
 M-K/3\le\max(4\cdot892+8\cdot132-188,
               4\cdot898+8\cdot120+14\cdot6-190)=4446 .
$$

## The quadratic target

Let $r=5.116336$, $d=24.1666$ and suppose $L+rI\ge0$. Use the
[geodesic argument](Geodesic.md#the-quadratic-target), with $X=A^2$,
$H_r=9X^2+(6r-274)X+(35+r)^2$. For any monic quadratic f,
$$
 Y=C_{16}+(d-X)XH_r f^2/9,\qquad \tau(Y)\ge5K.
$$
After cancellation of degree eight write $Y=Z+h C_{14}$ with
$\deg Z\le6$. Then $5K\le\tau(Z)+5hM$.
The [checker](Fourteen.py) uses the moments
$(1,5,45,485,5725,71525,929805+5J_{12})$ and checks a positive
degree-six coefficient in Z in both cases.

* For $J_{12}\le24$ use
  $f=X^2+(d-(6r-274)/9-64)X/2+4.8356$.
  Then $h=0$ and $\tau(Z)<-2802$ even at 24.
* For $J_{12}=36$ use $f=X^2-6.508983X+5.251295$.
  Then $h=981539/4500000$ and
  $5K-\tau(Z)-5h(4446+K/3)>3.8$ at $K=912$.
  The left side increases with K, and the triple calculation gives
  $K\ge912$. This contradicts the preceding bound on M.

## The quartic target

Use the same argument with
$$
 U_m(x)=6[x>0]+(10-6/m+[m=3]\cdot4/3)x-4(x-2)_+ .
$$
The two rotation inequalities for $z_s,e_s$ give a total reward of at
least $10M$. On a diagonal subtract $3\sum_{i\ne j}y_i y_j/m$ from
the sum of rewards. The three maxima are $14,34,54$. Hence the matrix
bounds after subtracting $g_s/m$ are $56,136,216$. If a row or column
is empty, every diagonal has a zero. The same check then gives bounds
of 124 and 200 for $m=2,3$ respectively.

Here we also need the smaller cases. Take all cliques of weight at
most 24 in the same graph with the same single-class exclusions as
[TripleWalk](TripleWalk.py). No further exclusions on those cliques
are needed. Including the 20 cases of weight 36 gives 143 sets up
to common scaling. For all of them the replay checks $m_s\le3$,
multiplicity one on all 16 periodic prefixes and at most six starts
with equal outer turns. The sum of the matrix bounds is
$56\cdot1024+80(96+J_{12})\le67904$ since 96 prefixes have the
extra alternative from a decagon.

* For the periodic prefixes $U_1(x)\le10x$. The earlier argument
  gives $\sum_{\mathrm{periodic}} n_s\le6$. Thus replace
  $16\cdot56$ by at most 60.
* There are 96 nonperiodic neighbors of periodic prefixes, all
  of multiplicity two or three. For example $ababc$ with $c\ne a$
  follows $babab$. Its b-row total equals the c-column total of
  $babab$. Each such transition uses a different column of a
  specified periodic prefix. At most six of those columns can be
  nonempty in total. Similarly at most six transitions coming
  **into** periodic prefixes have nonempty corresponding rows.
  These two families of nonperiodic neighbors are disjoint, since
  alternating both the first four and the last four digits gives
  a periodic prefix. Thus at least 84 neighbors have an empty row
  or column, saving at least 12 each.

Consequently
$$
 10M-K\le67904-16\cdot56+60-84\cdot12=66060 .
$$

Suppose $W+70.88\ge0$. By the [incidence and geodesic bounds](Geodesic.md),
on vertices $H=12X^2-217X+785+70.88$ is positive semidefinite.
Put $d_7=24.1666$, $d_6=23.95$ and
$$
 \begin{aligned}
 g_7 &= X^2-17.52X+12.63, &g_6 &= X^2-17.50X+12.60,\\
 t &= -64+d_7+217/12+35.04-10=49349/15000 .
 \end{aligned}
$$
Apply the bounds to $XH g_7^2$ and $H g_6^2$ of degrees seven and six.
Then
$$
 Z=C_{16}-10C_{14}+(d_7-X)XH g_7^2/12+t(d_6-X)H g_6^2/12
$$
satisfies $\tau(Z)\ge5(K-10M)\ge-5\cdot66060$. The terms of degrees
eight and seven cancel. The coefficient of degree six is positive,
yet $\tau(Z)+5\cdot66060<-243$ even at $J_{12}=36$. This contradicts
the lower bound.

Run `python3 -B research/burnside-positions/Shift/Fourteen.py` from
the repository root. This reuses the archived exclusions and runs the
scalar replays. It does not repeat the underlying coset scans.
