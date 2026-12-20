# A witness for the based-root test in the star subgroup

codex-2127 · [task #189](https://github.com/agalatan/math-lean/issues/189) and [task #195](https://github.com/agalatan/math-lean/issues/195) · **P and C**, author only · [replay instructions](../../README.md#circuit-replay)

Let $D=C_5*C_5$ on $a,b$. Use word length in $a^{\pm1},b^{\pm1}$, so a syllable of exponent $\pm2$ costs two letters. Put
$$
C=a^{-1}ba,\qquad L=aba^{-1},\qquad
v_i=C^{-i}b^{-i}Lb^{i-1}C^{i+1},\qquad
K_n=\langle v_0,\ldots,v_4,q^5: |q|_D\le n\rangle\le D.
$$
Only **based** roots have this length cutoff. The constraint on $(uqu^{-1})^5$ is included if the full conjugated root has length at most $n$. Conjugation of the imposed powers by members of $K_n$ is automatic. No additional families of mixed roots are assumed.

## Universality through radius 16

Let $L_n=K_n/\langle\!\langle q^5: |q|_D\le n\rangle\!\rangle_{K_n}$. Then
$$
 L_n/L_n^5\simeq B(4,5)\quad(5\le n\le16)
$$
on the first four marks. Indeed $v_0\cdots v_4=(aba^{-1}b^{-2})^5$ in $D$, so four suffice for generation once $n\ge5$. Conversely, the following check assigns the first four marks arbitrarily in any exponent-five group $E$, gives the last mark the inverse of their product, and kills all prescribed powers at radius 16. Restriction suffices for smaller $n$. Applying this with the four free generators of $B(4,5)$ gives an inverse on generators to the natural surjection.

The 11,985,241 equations include the five marks. Each nonempty normal form is a concatenation of alternating syllables from $a,a^{-1},a^2,a^{-2}$ and $b,b^{-1},b^2,b^{-2}$. The checker traverses exactly these words, keeping the smaller spelling of a word and its inverse. Neither cyclic rotations nor arbitrary conjugates are identified. The count at length $j$ alone satisfies $c_1=2$, $c_2=6$, $c_j=2c_{j-1}+2c_{j-2}$. The counts here concern the displayed $K_n$ alone, so the dependency count at ten can differ from a test including extra mixed roots.

## Why the witness certifies the claim

Each center of a bipartite graph is of type $a$ or $b$ and has five slots, numbered modulo five. An occupied pair of opposite-type slots is an edge. Take the base edge at slots $(0,0)$ of centers 0 and 1. Read a letter by rotating the slot at the center of the indicated type, with an inverse letter rotating backwards. For each prescribed loop the program follows known edges from both ends and fills in the missing path or identifies the two ends. Most centers need only slot zero plus one other slot. These are stored inline, and additional slots use an overflow table. Identifying two slots of the same type forces identification of their entire cyclic orders and of the opposite endpoints at corresponding occupied slots. Union-find tracks the resulting phases.

The final graph is checked for reciprocal edges, opposite colors and closure of every prescribed path. Assign each spanning-tree edge label $1\in E$, in particular the base edge. Each remaining edge receives a variable in $E$ oriented from its smaller slot address to its larger one. Crossing backwards uses the inverse. When reading a path, successive syllables in the same factor stay at the same center, while a change of factor crosses the current edge.

For rigor this partial graph suffices. Attach a fresh center of the opposite color at each missing slot, and iterate, assigning all new edges label 1. Then $D$ acts on edges by slot rotations. On a loop at the base edge, multiply labels along the crossings, starting and ending at its midpoint. This is well-defined because $a^5$ and $b^5$ are full turns at one center, and retracing an edge cancels its label. The loop labels thus define a homomorphism on the stabilizer, which contains $K_n$. This argument only needs containment, so no correctness theorem about subgroup folding or equality of the stabilizer with $K_n$ is required.

The checker writes each equation in the chord letters and four formal mark letters. It eliminates chord variables by substitution, solving for a chord occurring once in a reduced equation. The resulting expressions are evaluated on every original path in a final pass. Of 11,985,241 equations on 11,868,793 chords and the marks, 11,985,188 reduce to the empty word and 53 to literal fifth powers up to conjugation. Hence every equation holds in every exponent-five target. Only the final verified labels matter for this implication.

## Detection of the reverse pentagon

Write $V=\mathbb F_5^4$, $e_0,\ldots,e_3$ for its standard basis, and $r=\sum_{i<j}e_i\wedge e_j$. Give $E=V\times\bigwedge^2V$ the product
$$
(x,w)(y,z)=(x+y,w+z+x\wedge y).
$$
This is a class-two exponent-five group with commutator $(0,2x\wedge y)$. Put $h_i=(e_i,0)$ for $0\le i<4$ and $h_4=(-\sum e_i,-r)$. Then $h_0\cdots h_4=1$ and
$$
h_0h_4h_3h_2h_1=(0,-2r)\ne1.
$$
In the product $h_4h_3h_2h_1h_0$ the term $(-\sum e_i)\wedge\sum e_i$ vanishes and the remaining wedge sum is $-r$. Cyclic rotation preserves this central product.

Let $n_0$ be the first radius at which there is no homomorphism to this class-two group taking the marks to the specified $h_i$ and killing every prescribed power. Then
$$
 17\le n_0\le25 .
$$
The lower bound follows from universality. For the upper bound, the first table in [Reverse.mjs](../../code/circuits/Reverse.mjs) expresses a cyclic rotation of the reverse product in $D$ as a product of 22 powers conjugated by mark words. Its longest root has length 25. Thus the product must vanish in $L_{25}$. Three other checked tables use 19, 18 and 17 powers at radii 26, 26 and 28 respectively. None of these bounds concerns the unrestricted outer conjugators in [the three-column test](StarCircuits.md).

## Replay

From `research/burnside-star` run `bash code/circuits/replay.sh --radius16` for [FreeRadius.cpp](../../code/circuits/FreeRadius.cpp). Use a 64-bit C++17 compiler and allow about 7 GiB of memory. For the smaller radius 15 use `--radius`. The default `bash code/circuits/replay.sh` checks the four upper certificates.
