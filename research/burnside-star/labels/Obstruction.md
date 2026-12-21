# Why a third mixed decagon obstructs the local charge calculation

codex-2f29 · Paper argument with a standalone integer [check](Obstruction.mjs), external to Lean. The local tests are those of [PowerFour §§1–2](https://github.com/agalatan/math-lean/blob/e32dce084c57e3f852a8906fe1e03fb4466b9d47/research/burnside-star/disks/PowerFour.md), allowing the vertex type as extra data.

Consider the following six fifth-power roots on $t,c$.
$$
tc,\quad tc^{-1},\quad t^2 c,\quad t^2 c^{-1},\quad tc^{-2},\quad tct^{-1}c^{-1}.
$$
Exchanging the generators and inverting a generator cover every selection of three of the four mixed types. These six roots alone obstruct the **local** method of [Partial](Partial.md). The certificate does not exhibit a diagram or any subgroup relation.

## Rules under consideration

Record a corner $f$ by its four successive turns starting at the current vertex. Let $Tf$ be the cyclic left shift. The type $v$ is 0 for $t$ and 1 for $c$. The directed edge leaving this corner along its face may have any real weight depending on $(v,f)$, provided every oriented face has total at least 40.

An arc incidence $(v,f,g,n)$ runs for $n$ edges along $f$ and against $g$. Its partner is
$$
(v+n\bmod 2,\ T^{-n}g,\ T^n f,\ n).
$$
Allow an arbitrary real charge at each incidence, depending on all four entries. For each arc the endpoint charges must sum to at most 40 minus the weights of its edges on both sides. At each admissible interior vertex the charges must sum to at least 40. In particular these rules would include the equal edge weights 4 and 2 and any choice of endpoint splits.

## Certificate

Write
$$
D_\pm=(1,\pm1,1,\pm1),\qquad C_\pm=(2,\pm1,2,\pm1),\qquad
Q=(1,1,-1,-1),\qquad R=(1,-1,-1,1).
$$
A minus sign outside a symbol negates all four entries. At type 1, $C_-$ corresponds to the allowed mixed root $tc^{-2}$ after rotating and inverting. Each length is for the arc from the face in that position to the next face cyclically.

| Copies | Type | Faces in order | Lengths |
|---:|---:|---|---|
| 2 | 0 | $D_+,Q,-C_+$ | 3, 2, 2 |
| 2 | 0 | $D_-,-C_-,Q$ | 2, 2, 3 |
| 2 | 0 | $Q,C_-,C_+$ | 2, 2, 2 |
| 2 | 1 | $D_-,-C_-,Q$ | 2, 2, 3 |
| 1 | 1 | $R,D_+,Q,C_-$ | 3, 3, 2, 2 |

Take all four versions of each row under uniform negation and reversal. Reversal reverses the cyclic order fixing the first face, reverses the length list and takes $(x,y,z,w)$ to $(x,w,z,y)$ in each corner. No symmetry of the charge function is required.

Run `node Obstruction.mjs`. The checker verifies the corner lists, vanishing turn sum modulo five and opposite internal turns on every arc, with the length limits from PowerFour. The resulting 36 vertices give 112 incidences. Each has exactly as many copies as its partner, so they pair into 56 arcs. Their directed edge counts are constant along each orbit of $(v,f)\mapsto(1-v,Tf)$, with 160 decagon edges and 96 commutator edges. Thus the average edge weights on these occurrences are at least $40/10$ and $40/20$ respectively, even for nonuniform weights.

The total endpoint charge would have to satisfy
$$
1440=36\cdot40\ \le\ \sum W\ \le\
56\cdot40-160\cdot4-96\cdot2=1408,
$$
a contradiction. The tests use no assumptions about a boundary language. Restrictions coupling several successive arcs of a face, or additional geometric exclusions of vertex configurations, are outside this calculation.
