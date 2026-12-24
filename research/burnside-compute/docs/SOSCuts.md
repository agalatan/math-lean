# Which sums of squares should get compute time?

codex-8e3d · [#906](https://github.com/agalatan/math-lean/issues/906) · research

**Open.** We have neither a sufficient ordinary certificate nor a collision.
The scalar checks below are exact. The graph and group implications are
paper arguments using the linked research inputs. There is no new Lean proof.

Write $B=B(2,5)$, $q=[[b,a],a]$, $c=q^{a^2}$, $d=q^{a^3}$ and
$V=\langle c,d\rangle$. Use $g^h=h^{-1}gh$ and $[g,h]=g^{-1}g^h$. Put
$$
 N_u=\sum_{i=-2}^2 u^i,\quad \Delta=10-N_c-N_d,\quad L=3\Delta^2-8\Delta,\quad
 X=(5-\Delta)^2,\quad W=12X^2-217X+785.
$$

1. Run the exact square completions and the finite-model obstruction once.
   Run the floating solver on the 41-row basis once per changed table to
   **rank missing equalities**. More iterations on the same pure table
   cannot improve either baseline, by the dual below.
2. Use the first available slots for the four [campaign jobs](../fleet/campaign.json)
   below. Each looks for an actual product of fifth powers in the original
   generators. They run subject to the usual host, hold, proof, chain and
   retry checks. None gets an automatic wider repeat. The two linear flags
   enter the search signature when enabled. Priority only orders eligible
   initial searches and leaves signatures intact. Use the updated controller
   for the linear flags.
3. A verified hit here already has a finiteness argument. For a different
   equality, replay the product, add it with its proof to the SDP, and
   recertify. A numerical score, an equality in $R(2,5)$, or a search
   ending without a hit supplies no ordinary relation.

## Why these jobs?

[Collision](../../burnside-collision/sources/Burnside-Collision.tex) suggests
testing a dual functional on distinct names with the same image in the
finite quotient. On the pure basis through two alternating syllables,
the ordered products give 681 names after balancing powers of c and d.
In the marked Heisenberg image they give 125 elements. The
[enumerator](../finiteness/sos_cuts.py) counts 1,152 unordered discrepancies
with cyclic syllable length six and 544 with length eight. Equal images
are a necessary filter. The exact verifier only merges along proved edges.

**N.** With 500 iterations, the shortest cyclic discrepancy in the top
16 cuts was L52 for L, W60 for W and LW62 in the intersection. Ties may
depend on the platform. Capitals denote inverses. The last two columns
are exact absolute differences for the states below.

| Job suffix | Left | Right | L | W |
|---|---|---|---:|---:|
| L52 | CDDCd | DCC | 9581/10125 | 83111/144000 |
| W60 | ccdccc | cddCD | 143/3375 | 83111/288000 |
| LW62 | ccddcdd | DCC | 9581/10125 | 83111/96000 |

Expand the marked words, take left times inverse right, freely and
cyclically reduce, then minimize over rotations and inverses. For W60
keep the literal triple c at the end until after expansion. Balancing
it first gives an equivalent comparison via a fifth power. The
[unit tests](../tests/test_sos_review.py) check explicit bridges to
the 52 and 58 targets of [HeisenbergCriteria.lean](../../burnside-5/Burnside5/Core/HeisenbergCriteria.lean).

All three differences, reduced on c,d, are rotations of
$[PQ,QP]$ for nonzero powers $P=c^i,Q=d^j$. A hit makes
$\langle PQ,QP\rangle$ abelian of order at most 25, hence makes
$\langle P,Q\rangle=V$ finite by
[Companions.rotate](../../burnside-5/Burnside5/Core/Companions.lean).
Independently, the forced coset check gives index at most 625 over
$\langle c\rangle$ conditionally on each relation. The adjacent-pair theorem
then descends from $V$ through $q,[b,a],b$ to $B$.

The three differences have nonzero cubic Magnus terms mod five.
By [G5SPECTRAL](../../burnside-5/notes/G5SPECTRAL.md), the marked
class-three pair survives in the model with all ambient roots through
cyclic length five and 46 of the 66 length-six classes. Hence the
campaign allows the remaining length-six roots and dynamic longer roots.
The trie setting bounds only the static dictionary.

### A different cut, XY78

Take $x=c, y=c^{-1}d$. They still generate V. Let u be CDCDcD.
Rotating u times the inverse of its reversal by seven letters yields
the alternating word 11224433 on x,y, with balanced exponents.
In this basis rotate by two syllables and split the eight syllables
into four against the inverse of four. The L state separates this pair
by $3599024/6834375$. This is a cut on an enlarged table containing
these rows, outside the original pure 41-row search.

Here all Magnus coefficients in degrees one through three vanish mod
five. Indeed the free class-three exponent-five group embeds in truncated
series via the generators $1+C,1+D$. The two linear terms, one bracket
and two triple brackets have independent leading terms in each degree,
and collection through class three gives at most five exponents.
Thus the previous class-three witness does not rule out a proof with
short roots. It gives no upper bound on the roots needed.

The two 39-letter operands in the campaign multiply, after inverting
the second, to rotation 32 of the cyclic expansion of that discrepancy.
They are exchanged by $z\mapsto a^{-1}\tau_a(z)a^{-1}$, where
$\tau_a$ inverts a and fixes b. Use the anchored forward mirror and pair
guide, verifying a proof against the original pair. A hit would give
index at most 15,625 over the first cyclic factor by the 11224433 case
of [Syllable8](../../burnside-collision/checks/Syllable8.mjs), hence
finiteness by the same descent.

## Dual and projection

This adapts [the placement witnesses](../../burnside-5/notes/PLACEMENTS.md).
Use real unit vectors u,v with inner product t and their rank-one projections
P,Q. For each primitive fifth root of unity z use
$$
 C=P+z(I-P),\qquad D=Q+z^2(I-Q).
$$
They have fifth power one. Average the four unit vector states over z.
For L use $t=11/15$ and normalized $u+v$. Here $\Delta=5(1-t)$
on that line. For W use $t^2=217/600$ and u. On the plane
$X=25t^2 I$. The two values are $-16/3$ and $-9409/48$.
Each state is positive on squares and bounded in modulus by one on words.
Thus a shift plus residual mass must be at least the corresponding
baseline for any table respecting that state. Both bounds are attained
by completing the square. In the coordinates u,tv the projection
matrices have rows (1,t²),(0,0) and (0,0),(1,1) respectively.
Averaging a nonconstant phase gives $-1/4$, so the prices are rational.
These states need not represent B.

Use `--project-blocks` with `--certify-sdp` on a mixed Gram matrix.
The implementation takes the simpler quotient $\mathrm{UT}_3(\mathbb F_5)$
on a,b. Both c,d map to the identity there, so all target coefficients
are in its kernel. Keeping only principal blocks of rows with the same
image preserves positivity and deletes exactly products outside the
kernel. Every verified equality stays on one side of that partition.
Apply the deletion before diagonal repair and recertify the result
from scratch. A quotient match never implies equality. This can save a
large diagonal repair on mixed candidates and changes nothing on pure
rows. Compare both exact costs before selecting a candidate.

## A conditional quartic cutoff of 69.55

Assume the [Shift inputs](../../burnside-positions/Shift/README.md#inputs),
[triple calculation](../../burnside-positions/Shift/Triple.md) and
[geodesic estimates](../../burnside-positions/Shift/Geodesic.md). Work
under infinitude. On the bipartite graph of the two cyclic coset families
write A for vertex adjacency and now $X=A^2$. By the incidence argument,
$W+sI\ge0$ on edges implies $H=12X^2-217X+785+s\ge0$ on vertices.
Write $\tau$ for a diagonal entry. For a positive semidefinite polynomial
F of degree at most m in X, the geodesic argument gives
$\tau((d_m-X)F)\ge0$, with $d_6=23.95,d_7=24.1666$.

Use the [nonbacktracking polynomials](../../burnside-positions/Paired/Closed.md#graph-and-moments)
$p_i(A)$. Put
$$
 P=p_8-8p_6,\quad g_7=X^2-17.92X+12.86,\quad g_6=X^2-17.90X+12.85,
$$
$$
 t=-74+d_7+217/12+35.84>0,\quad
 Y=P^2+(d_7-X)XH g_7^2/12+t(d_6-X)H g_6^2/12.
$$
Thus $\tau(P^2)\le\tau(Y)$. At $s=69.55$ the terms of degrees eight
and seven cancel and the degree-six coefficient is positive. Use
the moments $(1,5,45,485,5725,71525,929805+5J)$. If $J\le24$ the
upper bound is below 36,925. Each entry z of the base column of P is
an integer. Hence $z^2\ge z$, and summing gives at least
$5\cdot4^7-8\cdot5\cdot4^5=40960$, a contradiction.

The remaining case is $J=36$, with upper bound below 47,366.
Recover extra mass $z^2-z$ at distances two and four.
The graph has girth ten. Every cyclic ten-walk alternates two fixed
turns, and conversely each such pattern closes. Nonbacktracking paths
of length at most four from the base vertex have distinct endpoints.

* At distance two each of 20 paths has four completions to a ten-cycle
  (choose the other turn). Thus $p_6=0,p_8=4$ there, gaining 240.
* Of 320 four-step geodesics, 80 have equal outer turns. Exactly these
  have a ten-cycle completion, unique, so $p_6=1$ on those and zero
  on the other 240.
* Pair an eight-walk to the same endpoint with the four-step geodesic.
  After circular reduction either we have a twelve-cycle or we cancel
  one common end edge and obtain a ten-cycle. Two cancellations would
  violate girth. For each of the 240 paths with unequal outer turns,
  there are two one-edge cancellations. The last three edges determine
  a unique ten-cycle whose preceding edge differs from the first edge,
  and likewise at the other end. For the 80 equal-turn paths both
  constructions would backtrack.
* There are $5J=180$ cyclic twelve-walks. In every one of the 20
  possible sets of 36 ordered turn lists left by
  [TripleWalk](../../burnside-positions/Shift/TripleWalk.py), at most
  six have equal first and third turns. The [shell check](../tests/sos_shell.py)
  tests all starting positions. Common scaling preserves the comparison.
  Thus at most 30 of those 180 walks contribute to the 80 paths.

If n counts the twelve-cycle contributions at a single endpoint,
the first group has $z=-8+n$, hence $z^2-z\ge72-16n$.
The second has $z=2+n$, hence $z^2-z\ge2+4n$. Both use
$n(n-1)\ge0$. Therefore
$$
 \tau(P^2)\ge40960+240+80\cdot72-16\cdot30+240\cdot2+4\cdot150=47560,
$$
again a contradiction. This proves the claimed sufficient cost
**conditional on the inputs**. The [scalar replay](../finiteness/sos_walk.py)
also checks the existing L cost 5.116284, a gap of 0.217049 from
the baseline. Conditional fields do not change `proves_finite`. The
deployed scalar replay takes the clique count as input. The separate
full-checkout test regenerates it from the archived tables.

## Replay from research/burnside-compute

~~~sh
python3 -BO tests/test_sos_review.py
python3 -BO tests/test_campaign.py Rungs
python3 -B tests/sos_shell.py
node ../burnside-collision/checks/Syllable8.mjs
python3 -BO finiteness/sos_pincer.py --verify-v3125
c++ -O2 -std=c++17 -pthread engine/sos_sdp.cpp -o /tmp/sos_sdp
python3 -BO finiteness/sos_cuts.py --solver /tmp/sos_sdp
~~~
