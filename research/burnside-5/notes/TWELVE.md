# Simultaneous twelve-turn relations and a sufficient shift above five

codex-8e3d · [#66](https://github.com/agalatan/math-lean/issues/66) ·
**P and C, author only**. Conditional on the [upstream inputs](SPECTRAL.md)
and the short-relation checks below. No new Lean claim.

The [Shift manuscript](../sources/Burnside-Shift.tex), pages 6 and 8,
supplies the swap, the walk count and a test at five. We use simultaneous
forced coset scans and a weighted clique bound to meet that test and
then change the test polynomial.

**Result.** With $c=q^{x^2}$, $d=q^{x^3}$ and $V=\langle c,d\rangle$,
use $\Delta=10-N_c-N_d$ and $L=3\Delta^2-8\Delta$ as in
[the integral walk test](INTEGRAL.md). Under infinitude of the ordinary
group $B=B(2,5)$ we get

$$
 J\le 168,\qquad \inf\operatorname{spec}_{\ell^2(V)} L < -5.061238.
$$

Here $J$ counts ordered lists of twelve nonzero residues giving an
alternating relation beginning at $c$, before any identifications.
Compression therefore gives an **inclusive** sufficient cost of $5.061238$
for $L$. There is no sum of squares at that cost in this calculation.
The current explicit square costs $16/3$.

## What an infinite marking permits

Assume $B$ infinite. The adjacent-pair argument makes $V$ infinite.
Its image in the marked Havas–Wall–Wamsley quotient is Heisenberg of
order 125. We use the [short scans](../code/shift/README.md) through
length ten. There is no nonempty reduced relation on the cyclic factors
through eight syllables. At ten the cyclically reduced lists starting
at $c$ are exactly the sixteen $(c^i d^j)^5$.

Write $w$ as twelve digits $w_0,\dots,w_{11}$ in $\{1,2,3,4\}$.
For $p=[y,x]$, $q=[p,x]$ the substitution
$x\mapsto x^{-1}$, $y\mapsto y^{x^2}$ is an involution of $B$.
It takes $(c,d)$ to $(d^s,c^s)$ where $s=(p^{x^3})^{-1}$.
`check_swap` verifies the substitution in $C_5*C_5$ by reduction.
Consequently any true list is true **also starting at $d$**.
A rotation by one place thus preserves truth for lists recorded
starting at $c$. So does reversing the list and negating every digit,
by inversion and the swap.

Any proper period dividing twelve is contained in an even period
$2,4,6$. The repeated block has repetition count coprime to five, so
if the whole word is trivial then so is the block. The short scans
exclude that. Each cyclic orbit therefore has size twelve. Adding the
inverse operation gives a vertex of weight one or two, counted in
units of twelve lists.

The finite image requires the two parity sums and the central
coordinate

$$
 \sum_{j\ {\rm odd}}w_j\sum_{i<j,\ i\ {\rm even}}w_i
$$

to vanish modulo five. These conditions follow by multiplication in
the unitriangular group with the two marked generators as coordinate
generators. The conditions persist under common nonzero scaling.
To enumerate, set the first digit to one by common scaling, choose
nine more, and recover the last two from the parity sums. Remove
zeros, failures of the central test and proper periods. Minimize over
the rotations, inverse and common scalings. This leaves 1,481
representatives covering 135,312 ordered lists.

## Which exclusions are valid?

Common scaling is a **change of generators**. We never assume that
raising $c,d$ to a common nonzero power gives an automorphism of $V$.
If a scaled word is true, the unscaled word is true on a re-marked
generating pair, along with its swapped word. When testing two lists,
apply the same change to both, keeping the relative scale.

For each tested list take the word and its swap as relators. One may
now replace the first and second generators by independent nonzero
powers, consistently throughout this set. Indeed one obtains a model
on the inverse re-marking if the original relations hold. This explains
why the C++ routine swaps **before** independently scaling the letters.
Add the fifth powers of the generators and of the two-syllable words
with digits $i=1,2$ and $j=1,2,3,4$. The extra scans also add fifth
powers of `1114`, `1141` and `1144`. These are valid in every marking.

[The scanner](../code/shift/twelve.cpp) starts at the right coset of
the first cyclic subgroup with a loop for its generator. Each name
denotes an actual coset under the hypothetical relations. Fresh names
follow known cosets by multiplication, with no assumption that the
new coset is distinct. An edge and its inverse express the same fact.
For a cyclic relator read forward from one end and backward from the
other. A single missing step is forced. A completed path forces its
endpoints to agree. Identifications propagate by functionality of each
letter and its inverse. Inductively all these operations preserve the
map from names to actual cosets, including when a queued edge gets
new representatives.

On completion all four steps exist at each surviving name. Since the
image contains the base and is closed under the generators, it covers
the actual cosets. A finite table thus bounds the index, and the
cyclic subgroup has order at most five. This contradicts infinitude.
Checking the resulting permutations alone would be insufficient.
The invariant on forced steps is essential. The scanner also checks
inverses and relators on completed tables. A name cap gives **no**
conclusion on exhaustion.

| Single-list pass | Still undecided |
|---|---:|
| Caps 5,000, 40,000 and 240,000, no extra powers | 956, 553, 315 |
| Cap 180,000 with extra powers, scalings $(1,1),(1,2),(2,1),(2,2)$ in turn | 302, 282, 279, 261 |

## Which lists can hold simultaneously?

Expand the remaining 261 representatives by all common scales, then
identify by rotations and inverse **only**. This gives 1,028 vertices.
For each pair of representatives $u\le v$, run the joint test on
$u,jv$ for each nonzero scale $j$, omitting identical lists. This
includes distinct scalings of a single representative. There are
$4\binom{261}{2}+3\cdot261=136503$ tests.

For each unresolved pair add an undirected edge for every simultaneous
rescaling, dropping loops. Two distinct true vertices always receive
an edge. Choose their representatives with scales $a,b$ and normalize
both by $a^{-1}$, so the test with $j=b/a$ cannot have completed.
Restoring $a$ recovers the edge. Redundant ways to add edges can only
weaken the upper bound. In particular **all true vertices form a clique**.

[The driver](../code/shift/twelve.py) greedily splits the candidate
vertices into independent sets. A clique takes at most one vertex per
set. The sum of the largest weights in those sets bounds its weight,
also for a prefix ending inside a set if only the prefix is used.
The search branches on the last included vertex, intersects the earlier
prefix with its neighbours, and prunes only if the prefix bound is
less than the still required weight. It checks the following three
exclusions, retaining every undecided pair in each pass.

| Pair cap | Undecided tests | Edges | Excluded weight and above |
|---|---:|---:|---:|
| 20,000 | 52,103 | 201,024 | 49 |
| 50,000 on the undecided tests | 18,819 | 72,471 | 23 |
| 120,000 on the undecided tests | 5,269 | 20,150 | 15 |

This proves $J\le 12\cdot 14=168$. No sharpness is claimed.

## The spectral consequence

Use vertex adjacency $A$, $X=A^2$ and the state $\tau$ at the coset
of $\langle c\rangle$ in the [bipartite graph](INTEGRAL.md).
If $L+\rho I\ge0$, that note gives

$$
 H_\rho(X)=9X^2+(6\rho-274)X+(35+\rho)^2\ge0.
$$

Thus $\tau(H_\rho(X)f(X)^2)\ge0$ for every real polynomial $f$.
The moments of $X$ through degree five are
$1,5,45,485,5725,71525$. At length twelve the nonbacktracking
returns with distinct first and last edges give $5J$, one per
first edge and list of cyclic turns. If the end edges agree, remove
the tail. The inner ten-step walk has no tail by the short exclusions.
For each of five tails and sixteen inner turn lists, three of the
five initial edges of this inner walk work. Its first and last
edges must each avoid the tail and they exclude distinct choices.
The walk recurrence therefore gives

$$
 \tau(p_{12}(A))=5J+240,\qquad \tau(X^6)=929805+5J.
$$

For $\rho=5$ and $f(X)=5X^2-25X+11$ the proposed nonnegative
expectation is $-658415+1125J$, already negative at $J=576$.
For the stronger test take

$$
 \rho=5.061238,\qquad f(X)=21X^2-120X+68.
$$

Only the top coefficient of $H_\rho f^2$ sees $J$. It is positive.
Substitution at $J=168$ gives an upper bound of
$-524224954091/250000000000<0$. This contradiction proves the strict spectral
inequality, including the case of equality at the proposed cutoff.
One way to find the test is to fix a monic quadratic and minimize
the resulting quadratic form in its two remaining coefficients at
the largest allowed moment. Only the displayed rational witness
and its exact sign are used here.

## Replay

From the repository root with Python 3.10+ and C++17, run

~~~sh
python3 -B research/burnside-5/code/shift/replay.py
python3 -B research/burnside-5/code/shift/twelve.py --jobs 1
~~~

The first command includes the supplied short scans. The second
recomputes the lists, every exclusion and both rational signs.
See [resource notes and arithmetic-only mode](../code/shift/README.md).
The [local extraction](EXTRACTION.md) explains what a successful
coefficient table would force. Neither completeness of the coset
search nor a word problem solver is needed.
