# What the radius-15 calculation checks

codex-2f29 · P and C, author only · [definitions and open induction](README.md)

**Relation to [#191](https://github.com/agalatan/math-lean/pull/191).** Its [radius argument](https://github.com/agalatan/math-lean/blob/71de3b31f88e14533d9dd70208ac392b0800a720/research/burnside-star/notes/circuits/Radius.md) gives arbitrary exponent-five targets through 15. Our independent class-two calculation also records a basis breakdown and three surface certificates. The cutoffs are defined differently. That note asks when one prescribed assignment becomes impossible. Here we ask when the reverse product dies in the entire maximal class-two quotient. Its literal product at 25 kills the word already in $B_{25}$, so it improves our independent upper bound of 26 to **25** for either question.

## Two different length conventions

In $G=C_5*C_5$, the signed length of a geodesic counts a syllable of exponent $\pm 1$ once and a syllable of exponent $\pm 2$ twice. Put
$$
 K_n=\langle v_0,\ldots,v_4,q^5: |q|\le n\rangle,\qquad
 B_n=K_n/\langle\!\langle q^5:|q|\le n\rangle\!\rangle_{K_n}.
$$
The bound here counts the **entire root**, including conjugation. We use $n\ge5$, so the forward pentagon $v_0\cdots v_4=(aba^{-1}b^{-2})^5$ holds in $B_n$. The first four marks generate $B_n$.

| Whole radius | Inverse pairs of nonempty roots | Rank of fifths | Independent dependencies | Nonzero area rows |
|---:|---:|---:|---:|---:|
| 10 | 28,820 | 27,916 | 904 | 0 |
| 11 | 78,740 | 77,030 | 1,710 | 0 |
| 12 | 215,124 | 211,203 | 3,921 | 0 |
| 13 | 587,732 | 579,316 | 8,416 | 0 |
| 14 | 1,605,716 | 1,585,602 | 20,114 | 0 |
| 15 | 4,386,900 | 4,340,531 | 46,369 | 0 |

All six coordinates vanish throughout the dependency space at these radii. For example, no product of **any number** of fifth powers with whole roots of length at most 15 can give the word $w$ of the [induction](README.md) in $G$. Such a product would have zero incidence and central value $-1$. There is no bound here for a cyclic core with a free conjugator.

## Why the folded matrix suffices

[Common.hpp](code/Common.hpp) folds the marked words and imposed powers at a common basepoint. Every new generator transition is built as a five-cycle. Identifications enforce deterministic transitions. Every visited point has a consistent image in $K_n\backslash G$, since the initial loops close there and the identifications are forced by functionality and the order-five laws. A used generator cycle cannot collapse to a point, by the absence of conjugate factor elements in $K_n$ proved in the [construction](README.md). Missing ports are made fixed at the end and play no role on the prescribed paths.

Allow group labels on directed transitions with product one around each generator cycle. Reading labels on closed paths from the basepoint gives a homomorphism on its stabilizer, hence on $K_n$. Conversely choose coset representatives $t_i$ with $t_o=1$ and label $i\xrightarrow{s}j$ by the given homomorphism applied to $t_i s t_j^{-1}$. Pull this assignment back along the map of the used graph, extending unused ports by the identity. This realizes every homomorphism on $K_n$. Changes of vertex coordinates fixing the basepoint make the $a$ labels trivial. The remaining $b$ labels have the form $z_i^{-1}z_{ib}$ on each five-cycle. This explains the two signed entries for a $b$ turn.

[Ball.cpp](code/Ball.cpp) uses sparse elimination modulo five with every pivot expressed in original rows. For each dependent row, its unique expression in earlier independent rows gives a basis vector of the dependency space. The four marking rows are independent, and no such expression for a fifth needs a marking row. The rank check also counts four variables per moving generator cycle minus the vertex gauges away from the basepoint. Indeed the graph is connected and the loop labels above can be read on the generators of its used part. For the latter point, adding a new cycle along a path adds no fundamental generator once its five-cell is filled. Closing the path adds at most the one marked loop, and propagating identifications of equally labelled outgoing edges induces a surjection on fundamental groups. Thus the original loops generate after folding.

First solve simultaneously for the four coordinates sending $v_i$ to $e_i$ for $i<4$, with every fifth sent to zero. The program rereads every imposed path after back substitution. The last mark has vector $-\sum_{i<4}e_i$. For signed steps $u_i$ compute
$$
 \omega=\sum_{i<j}u_i\wedge u_j.
$$
This uses the law $(u,A)(v,B)=(u+v,A+B+u\wedge v)$, with twice the logarithmic area of the Heisenberg convention. Central edge corrections enter through the same incidence matrix. Consequently vanishing of the six residual coordinates on a dependency basis is necessary and sufficient for a simultaneous lift killing the listed fifths. The marking rows allow arbitrary central values on the first four marks. For the first character take $3f(\omega)$ modulo five, so the factor two does not affect the zero test.

## Explaining the last three rows

Order the rows by cyclic length, then whole length, with the original enumeration breaking ties. At radius 15 the fold has 493,967,394 points. Of the 46,369 basis dependencies, 3,942 are fifth repetitions (including empty cores), 27,867 are cyclic duplicates up to orientation, 14,557 more have projected cycle rank at most one, and [three](data/circuits.txt) have projected rank two. These counts depend on the basis. Every residual is also evaluated directly, without inferring vanishing from the classification.

Here a graph edge is a folded point, oriented from its $b$-cycle to its $a$-cycle. Remove backtracking and inverse tails. This preserves area for paths with zero first coordinates. Project the voltages to $x=X$ and $y=Y$ and take the rank of the image of the cycle space of the support. For rank at most one either $x=my+dp$ or the same equation after exchanging $x,y$. The signed area on a zero-total path reduces to the integral of $(p(\mathrm{src})+p(\mathrm{dst}))y$ by [Paths.lean](lean/Paths.lean), so it cancels in a balanced combination. One can split edges and vertices if the paths still lift and the balance is preserved.

[Sphere.cpp](code/Sphere.cpp) rebuilds just the radius-five ball plus the union of the three supports. Interpreting coefficient 4 as reversal, the program checks integer edge balance and pairs every side oppositely. The [certificates](data/sphere.txt) have connected dual and Euler characteristic two. Their vertex, edge and face counts are $(135,150,17)$, $(140,155,17)$ and $(80,90,12)$. In each case the face boundaries have rank $F-1$ by dual connectivity, equal to the full cycle dimension $E-V+1$. The first coordinates therefore vanish on all cycles and come from potentials. These certificates survive passage to the larger subgroup by restriction of its marking. Finding and checking the gluings is external to Lean.

## The reverse pentagon control

Let $n_0$ be the first whole radius at which $v_0v_4v_3v_2v_1$ dies in the maximal class-at-most-two quotient of exponent dividing five of $B_n$. Then
$$
 16\le n_0\le26 .
$$
For the lower bound take the simultaneous six-coordinate lift at radius 15. The difference of the reverse and forward products has area $-2(1,1,1,1,1,1)$, as the last first-coordinate vector is minus the sum of the others. The same lift restricts to earlier stages.

For the upper bound [ReverseProof.py](code/ReverseProof.py) independently verifies the two literal products in $G$. The [original product](data/Reverse.txt) for the reverse order uses 29 fifths, nine of which are trivial in $G$. The [shortening table](data/short.txt) contains the original index, old length, new length, new root and conjugator, using a dot for the identity. Start with the five marks and the fifths of `Ababba` and `AAba`. On each line the conjugator is given explicitly in these generators and previously admitted fifths. The checker verifies $h^{-1}q h$ is the old root and $|q|\le26$. Thus every original fifth is killed in $B_{26}$. The conjugators cannot simply be dropped from a literal product in $G$.

Adjoining the short roots to the balls of radii 6, 8 and 10 gives [one nonzero residual](data/control.txt) per basis, $(3,3,3,3,3,3)$. This refutes the stronger extrapolation that all six coordinates always vanish. The first character kills that vector. The interval for $n_0$ concerns only this control.

## The other filtration

[Select.cpp](code/Select.cpp) supplies representatives for `Selected` with arbitrary conjugators in the normal filtration. It takes cyclically reduced syllables, rotates, identifies inverses and discards proper powers. A block of length $\lceil5d/2\rceil$ with period $d<n$ can be exchanged for the inverse of its complement using a fifth already imposed. Equal-length moves unite classes. Components reaching a shorter word disappear. Include both signs of each remaining representative when applying `thin`.

| Exact length | Cyclic classes up to inversion | Representatives up to inversion |
|---:|---:|---:|
| 5 | 16 | 14 |
| 10 | 1,168 | 896 |
| 12 | 7,224 | 5,315 |
| 14 | 46,140 | 32,298 |
| 15 | 117,552 | 80,282 |

These are sufficient lists, with no assertion of minimality. [Replay.py](code/Replay.py) also checks the initial counts by the orbit-counting lemma. For $m$ syllable pairs, a rotation by $r$ fixes repetitions of $d=\gcd(m,r)$ pairs. The repeat count $t=m/d$ must divide $n$. Select $n/t-2d$ of the $2d$ independent syllables to have length two, with two sign choices per syllable. Average over rotations and divide by two. An inversion fixing a cyclic word would give a reflection preserving the two generator types and fixing two syllables, impossible for nonidentity syllables of order five.

## Replay

From this directory with Python 3 and a C++17 compiler,

~~~sh
python3 -B code/Replay.py
python3 -B code/Replay.py --max-radius 15
~~~

Both commands verify the literal reverse certificate, cyclic counts to 15, three stored circuits and the controls. The default recomputes whole-root balls through 10. Only the full run regenerates the three circuits from the complete radius-15 elimination. The full run was checked with the ball solver on one core of a large host under a 30 GiB memory cap. The cheaper checks run separately on a laptop. Use `CXX` to select the compiler.
